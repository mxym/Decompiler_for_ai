"""Exact indirect-call edges through equivalent local frame addresses."""

import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_transfer_paths import program
from test_sys_class_views import elf_fixture


def fixture(variant, *, elf=False):
    raw = bytes.fromhex
    code = raw("48 83 ec 68 4c 8d 54 24 20 48 8d 4c 24 30")
    lea = 0x1000 + len(code)
    code += raw("48 8d 05") + struct.pack("<i", 0x1080 - lea - 7)
    write = raw("49 89 42 10")  # [r10+0x10] and [rcx] denote the same bytes.
    if variant == "one arm":
        code += raw("45 85 c0 74 04")  # The taken arm skips initialization.
    if variant == "alias budget":
        code += b"\x90" * 17  # The defining frame copies are beyond the alias window.
    code += write
    if variant == "partial":
        code += raw("c6 44 24 37 12")  # Last byte of the observed pointer.
    elif variant == "unknown alias":
        code += raw("48 89 02")         # No relationship between rdx and rsp.
    elif variant == "unknown call":
        code += raw("41 ff d3")         # An opaque call can change the slot.
    else:
        code += raw("48 c7 44 24 38 00 00 00 00")  # Starts one byte past the pointer.
    site = 0x1000 + len(code)
    code += raw("ff 11 48 83 c4 68 c3")
    if elf:
        data = elf_fixture(relative=True, call=True)
        data[0x1000:0x1000+len(code)] = code
    else:
        data = program(code)
        struct.pack_into("<I", data, 0x4e4, 0x1000 + len(code))
    return data, site


def run(exe, root):
    for elf in (False, True):
        for variant in ("positive", "partial", "unknown alias", "unknown call", "one arm", "alias budget"):
            data, site = fixture(variant, elf=elf)
            path = root / f"{variant}.{'elf' if elf else 'exe'}"
            path.write_bytes(data)
            output = subprocess.check_output([exe, path, "--session=full", "--json=v2"],
                                             input=b"calls entry 32\nxref 0x1080 32\n", timeout=20)
            calls, xrefs = map(json.loads, output.splitlines())
            row = next(line["text"] for line in calls["lines"] if int(line["at"], 16) == site)
            assert ("+0x1080" in row) == (variant == "positive"), (variant, elf, row)
            proven = [line for line in xrefs["lines"] if line["text"] == "indirect-call"]
            assert proven == ([{"at": f"0x{site:x}", "text": "indirect-call"}] if variant == "positive" else []), (
                variant, elf, xrefs,
            )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        os.environ["DFA_CACHE"] = str(Path(temp) / "cache")
        run(sys.argv[1], Path(temp))
