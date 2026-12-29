"""Cross-view regressions for shared predecessor and physical-write queries."""

import sys
import tempfile
from pathlib import Path

from test_sys_core_dataflow import session, text, write_fixture


def long_arm(exe, path):
    # Each arm establishes the subscript just before the join. Padding
    # after the taken edge should not consume its predecessor-search fuel.
    access = bytes.fromhex("8b449108 c3" if path.suffix == ".dll" else "8b449708 c3")
    for suffix, fixed, writer in (
        ("", True, "mov edx"),
        ("b203", True, "mov dl"),
        ("b600", True, "mov dh"),
        ("66ba0300", True, "mov dx"),
        ("b204", False, "mov dl"),
        ("b601", False, "mov dh"),
        ("66ba0301", False, "mov dx"),
        ("99", False, "cdq"),
        ("f7e3", False, "mul ebx"),
        ("87c2", False, "xchg edx"),
    ):
        alt = b"\x90" * 48 + bytes.fromhex("ba03000000 " + suffix)
        prefix = bytes.fromhex("ba03000000 85c0 74") + bytes([len(alt)]) + alt
        write_fixture(path, prefix + access)
        origin = f"origin {0x1000+len(prefix):x},rdx 64"
        commands = ("fields 1000", "explain 1000 100", origin, "function-asm 1000 100")
        fields, brief, sources, assembly = session(exe, path, *commands)
        assert "rdx*4" in str(assembly), assembly
        assert (text(fields) == ["arg1+0x14 read32"]) == fixed, (suffix, fields)
        assert ("rdx*4" not in str(brief)) == fixed, (suffix, brief)
        assert any(row.startswith(writer) for row in text(sources)), (suffix, sources)
        assert text(sources).count("mov edx, 0x03") >= 1, (suffix, sources)
        reverse = session(exe, path, *reversed(commands))
        assert list(reversed(reverse)) == [fields, brief, sources, assembly], (suffix, reverse)


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as directory:
        for name in ("flow.dll", "flow.so"):
            long_arm(exe, Path(directory) / name)
    print("[PASS] PE and ELF control-flow joins, implicit writes, partial register aliases and view order")
