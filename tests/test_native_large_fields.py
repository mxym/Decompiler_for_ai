"""Large input-field walks over generated PE and ELF data. No fixture is run."""
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_elf import framed
from test_native_query import image
from cli_views import session_row


def pe(code, slots=()):
    opt = 0x98
    raw = (len(code) + 511) & -512
    table = (0x1000 + raw + 4095) & -4096
    data = image()[:0x200] + code.ljust(raw, b"\xcc") + bytearray(512)
    struct.pack_into("<I", data, opt + 56, table + 4096)
    struct.pack_into("<II", data, opt + 136, table, 12)
    struct.pack_into("<IIII", data, opt + 248, raw, 0x1000, raw, 0x200)
    struct.pack_into("<IIII", data, opt + 288, 512, table, 512, 0x200 + raw)
    struct.pack_into("<III", data, 0x200 + raw, 0x1000, 0x1000 + len(code), 0)
    for i, target in enumerate(slots):
        struct.pack_into("<i", data, 0x240 + raw + 4 * i, target - table - 0x40)
    return data


def elf(code):
    data = framed()
    struct.pack_into("<IIQQQQQQ", data, 64 + 56, 1, 5, 0x1000, 0x3000, 0x3000, len(code), len(code), 0x100)
    struct.pack_into("<i", data, 0x30c, 0x3000 - 0x2000)
    struct.pack_into("<ii", data, 0x330, 0x3000 - 0x2030, len(code))
    return data.ljust(0x1000, b"\0") + code


def run(exe, root):
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))
    pad = b"\x90" * 4096

    def ask(data, *commands):
        path = root / "line_items.bin"
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                         input=("\n".join(commands) + "\n").encode(), env=env, timeout=30)
        return list(map(json.loads, result.splitlines()))

    def fields(code):
        answer, = ask(pe(code), "fields entry 64")
        assert "4096-instruction budget" in answer["scope"], answer
        return [row["text"] for row in answer["lines"]]

    # A write and a nested read are past the operand cache. Preserve the
    # address of the initial read when its write is discovered later.
    for fixture, entry, head in ((pe, 0x1000, "48 89 cb"), (elf, 0x3000, "48 89 fb")):
        code = bytes.fromhex(head + " 8b 43 08") + pad + bytes.fromhex("48 8b 53 10 8b 42 18 89 43 08 c3")
        data = fixture(code)
        command = f"fields {entry:x}"
        full, first, second, page, last = ask(data, command, command + " 2", "next",
                                             f"asm func:{entry:x} 4 4098", command)
        assert full == last and first["lines"] + second["lines"] == full["lines"], full
        assert [line["rva"] for line in page["lines"]] == [entry + n for n in (4102, 4106, 4109, 4112)], page
        assert [(line["rva"], line["text"]) for line in full["lines"]] == [
            (entry + 3, f"arg1+0x8 read/write32 write@+{entry + 4109:x}"),
            (entry + 4102, "arg1+0x10 read64 ptr"),
            (entry + 4106, "*(arg1+0x10)+0x18 read32"),
        ], full
        # Either query may have populated the session's flow listing.
        for prior in ("calls", "asm func:"):
            _, repeated = ask(data, session_row(prior, f"{entry:x} 2"), command)
            assert full == repeated, (full, repeated)

    # Operand and output limits are independent. Keep the first and last
    # addresses of a second page even after an intervening body query.
    items = b"".join(b"\x8b\x81" + struct.pack("<i", i * 4) for i in range(4200))
    data = pe(items + b"\xc3")
    first, rest, _, again = ask(data, "fields entry 4096", "next", "explain entry 2", "fields entry 4096 4096")
    assert first["next_skip"] == 4096 and not rest["limited"] and rest["lines"] == again["lines"]
    assert [(row["rva"], row["text"]) for row in first["lines"] + rest["lines"]] == [
        (0x1000 + 6 * i, f"arg1+0x{4 * i:x} read32") for i in range(4200)
    ]

    # An early join gets another predecessor only after the deferred arm
    # has been followed. The register can be changed even by a byte write.
    head = bytes.fromhex("48 89 cb 45 85 c0 75 04 8b 43 20 c3") + pad
    for assignment, want in (("48 89 cb", ["arg1+0x20 read32"]),
                             ("48 89 d3", ["one of {arg1, arg2}+0x20 read32"]),
                             ("b3 01", [])):
        arm = head + bytes.fromhex(assignment)
        body = arm + b"\xe9" + struct.pack("<i", 8 - len(arm) - 5)
        assert fields(body) == want, assignment

    # Two arms of an unrolled copy share the last store. Keep the single
    # physical site and both possible output arguments, including after
    # the ordinary operand cache is exhausted.
    for fixture, entry, branch, store in ((pe, 0x1000, "45 85 c0 74 03 48 89 d1", "89 41 18 c3"),
                                          (elf, 0x3000, "85 d2 74 03 48 89 f7", "89 47 18 c3")):
        prefix = pad + bytes.fromhex(branch)
        data = fixture(prefix + bytes.fromhex(store))
        cmd = f"fields {entry:x}"
        first, page, again = ask(data, cmd, f"asm func:{entry:x} 2 4099", cmd)
        assert first == again and "conditional field accesses" in first["scope"], first
        assert "4096-instruction budget" in first["scope"]
        assert [(v["rva"], v["text"]) for v in first["lines"]] == [
            (entry+len(prefix), "one of {arg1, arg2}+0x18 write32")], first
        assert page["lines"][0]["rva"] == entry+len(prefix), page

    # Re-entering the loop changes the object. Both accesses are only
    # observations for the initial argument on the first visit.
    loop = bytes.fromhex("48 89 cb 8b 43 08 48 8b 5b 10") + pad + bytes.fromhex("48 85 db 0f 85")
    rows = fields(loop + struct.pack("<i", 3 - len(loop) - 4) + b"\xc3")
    assert rows == ["arg1+0x8 read32 (first pass)", "arg1+0x10 read64 (first pass)"], rows

    # No field may be attributed to a volatile input after an unknown
    # call, an implicit CDQ overwrite or an intervening narrow copy.
    for tail in ("ff d0 8b 41 08 c3", "99 8b 42 08 c3", "89 c9 8b 41 08 c3"):
        assert not fields(pad + bytes.fromhex(tail)), tail
    saved = bytes.fromhex("48 89 cb") + pad + bytes.fromhex("ff d0 8b 41 08 8b 43 0c c3")
    assert fields(saved) == ["arg1+0xc read32"]

    # The late block is also a local callee. The fall-through copy into
    # RBX is missing on the call edge. Collect this entry even without
    # rendering the indirect call's destination text.
    offset = len(pad) + 3
    for transfer in (b"\xe8" + struct.pack("<i", offset),
                     bytes.fromhex("48 8d 05") + struct.pack("<i", offset + 2) + bytes.fromhex("ff d0")):
        prefix = bytes.fromhex("48 89 cf") + transfer + bytes.fromhex("48 89 fb")
        data = pe(prefix + pad + bytes.fromhex("8b 43 14 c3"))
        cold, calls = ask(data, "fields entry", "calls entry")
        warm_calls, warm = ask(data, "calls entry", "fields entry")
        assert not cold["lines"] and cold == warm and calls == warm_calls, (cold, warm)
        site = 0x1003 if len(transfer) == 5 else 0x100a
        assert calls["lines"] and calls["lines"][0]["rva"] == site, calls

    # Missing destinations and oversized listings retain the original
    # prefix and its budget warning, without importing a speculative tail.
    prefix = bytes.fromhex("8b 41 04")
    late = bytes.fromhex("8b 41 08")
    for body in (pad + late + bytes.fromhex("ff e0"), pad + late + bytes.fromhex("eb fd"), pad * 3 + late + b"\xc3"):
        assert fields(prefix + body) == ["arg1+0x4 read32"]

    # The signed relative table spans two arms. The selector is cleared
    # only after the target has been computed. Each arm reads a distinct field.
    code = pad + bytes.fromhex("83 fa 01 77 16 89 d2 4c 8d 05")
    code += struct.pack("<i", 0x3040 - (0x1000 + len(code) + 4))
    code += bytes.fromhex("49 63 04 90 4c 01 c0 31 d2 ff e0 90 90 c3 8b 41 14 c3 8b 41 18 c3")
    result, arms = ask(pe(code, (0x201c, 0x2020)), "fields entry", "explain 2017[*] 2")
    assert [line["rva"] for line in arms["lines"]] == [0x201c, 0x2020], arms
    assert [line["text"] for line in result["lines"]] == ["arg1+0x14 read32", "arg1+0x18 read32"], result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(Path(sys.argv[1]).resolve(), Path(directory))
