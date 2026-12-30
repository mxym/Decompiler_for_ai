"""Conditional direct calls keep their ABI row until source projection."""
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import append_unwind, direct
from test_native_query import program


def check(exe, path):
    raw = bytes.fromhex
    # One physical E8 instruction occupies the entire conditional arm.
    # A test can separate an argument assignment from that instruction.
    for target, prefix, expected in (
        ("b801000000 c3", "", "sub_1000()"),
        ("31c0 c3", "", "sub_1000()"),
        ("89c8 c3", "b90c000000", "sub_1000(12)"),
        ("8d0411 c3", "b90c000000", "sub_1000(12,entry.edx)"),
        ("4889c8 c3", "4889d1", "sub_1000(entry.rdx)"),
        ("89c8 c3", "b107", "sub_1000(ecx)"),        # CL alone is not ECX=7.
        ("b801000000 c3", "b90c000000", "call +0x1000"),
        ("89d0 c3", "", "call +0x1000"),           # A hole is not a known argument.
    ):
        caller = raw("4883ec28 " + prefix + " 85d2 7405")
        site = 0x1010 + len(caller)
        caller += direct(0xe8, site, 0x1000) + raw("4883c428 c3")
        data, starts = program([raw(target), caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98+16, starts[1])
        append_unwind(data, ["01000000", "01040100 04420000"])
        path.write_bytes(data)
        focus = f"explain call:rva:{site:x} 1"
        for mode in ("--session=full", "--session"):
            commands = [focus, "explain 1010", "explain detail=full 1010", "asm func:1010", focus]
            output = subprocess.check_output([exe, path, "--json=v1", mode, "--source-map"],
                                             input=("\n".join(commands)+"\n").encode())
            one, brief, full, listing, again = map(json.loads, output.splitlines())
            assert one["lines"] == again["lines"], (one, again)
            row, = one["lines"]
            assert row["text"] == "if (edx) " + expected, (expected, row)
            assert row["src"] == [[site-4, site-2, site]], row
            calls = [r["rva"] for r in listing["lines"] if r["text"].startswith("call ")]
            assert calls == [site], listing
            for view in (brief, full):
                ips = [ip for item in view["lines"] for group in item["src"] for ip in group]
                assert ips.count(site) == 1 and site-4 in ips and site-2 in ips, view
            assert any("if (edx)" in item["text"] for item in brief["lines"]), brief


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(sys.argv[1]).resolve(), Path(work)/"conditional.dll")
