"""Prove index projections across branches. Analyze PE bytes without running them."""
import ast
import json
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_query import program
from cli_views import session_row


def session(exe, path, commands):
    raw = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=60)
    replies = list(map(json.loads, raw.splitlines()))
    assert len(replies) == len(commands)
    assert all("lines" in x and not x.get("limited") for x in replies)
    return ["\n".join(row["text"] for row in reply["lines"]) for reply in replies]


def check_edges(exe, path):
    load = "8b 44 91 08 c3"
    access = load + " 31 c0 c3"
    # MOVSXD and MOVZX can consume a narrow comparison. No assumption
    # that the caller zeroed the upper half of its argument.
    cases = [
        ("83 fa 05 75 07 89 d2 "+access, 28),
        ("89 d2 83 fa 05 75 05 "+access, 28),
        ("83 fa 05 75 05 "+access, None),
        ("80 fe 05 75 08 0f b6 d6 "+access, 28),  # DH
        ("80 fe 05 75 08 0f b6 d2 "+access, None),
        ("f6 c2 04 74 08 83 e2 04 "+access, 24),
        ("f6 c2 06 74 08 83 e2 04 "+access, None),
        ("83 e2 01 85 d2 74 05 "+access, 12),
        ("48 83 fa 05 72 0b 48 83 fa 05 77 05 "+access, 28),
        ("48 83 fa ff 7c 0b 48 83 fa ff 7f 05 "+access, 4),
        ("83 fa 05 72 0c 83 fa 05 77 07 89 d2 "+access, 28),
        ("83 fa 05 72 0a 83 fa 05 77 05 "+access, None),
        ("48 83 fa 05 41 89 d0 75 05 "+access, 28),
        ("48 83 fa 05 4c 89 c2 75 05 "+access, None),  # new value, same flags
        ("48 83 fa 05 85 c0 75 05 "+access, None),    # old value, new flags
        ("41 b8 05 00 00 00 49 39 d0 75 05 "+access, 28),
        ("48 83 fa 05 74 03 31 c0 c3 "+load, 28),
        ("48 83 fa 05 75 03 31 c0 c3 "+load, None),
        ("85 c0 74 07 ba 05 00 00 00 eb 05 ba 85 00 01 00 83 e2 0f "+load, 28),
        ("ba 05 00 00 00 41 b8 85 00 00 00 85 c0 49 0f 44 d0 83 e2 0f "+load, 28),
        ("48 c1 e2 3d 8b 44 d1 08 c3", 8),    # scaled out
        ("48 c1 e2 3c 8b 44 d1 08 c3", None),
        ("0f b6 d2 c1 ea 08 "+load, 8),
        ("0f b6 d2 c1 ea 07 "+load, None),
        ("83 e2 07 83 e2 08 "+load, 8),
        # A comparison may itself be skipped, or a different value can
        # reach the same consumer. Keep all incoming states.
        ("85 c0 74 04 48 83 fa 05 75 05 "+access, None),
        ("85 c0 74 07 ba 05 00 00 00 eb 05 ba 86 00 01 00 83 e2 0f "+load, None),
        # Preserve finite branch budgets when the other operand is complex.
        ("31 d2 "+"90 "*8+"49 d1 f8 4c 39 c2 73 05 "+access, 8),
    ]
    data, ips = program([b"\xc3"]+[bytes.fromhex(code) for code, _ in cases])
    path.write_bytes(data)
    verbs = ("explain", "fields", "asm func:")
    rows = [session_row(q, f"{ip:x} 128") for ip in ips[1:] for q in verbs]
    results = session(exe, path, rows)
    assert results == list(reversed(session(exe, path, list(reversed(rows)))))
    for i, (code, offset) in enumerate(cases):
        body, field, listing = results[3*i:3*i+3]
        assert "rdx*" in listing, (code, listing)
        if offset is None:
            assert field.startswith("arg1[rdx*"), (code, field)
        else:
            assert field == f"arg1+0x{offset:x} read32", (code, field)
            assert f"+ {offset}]" in body or f"+{offset}]" in body, (code, body)
            assert "rdx*" not in body, (code, body)


def check_stores(exe, path):
    # Store width, zero extension and high-byte position come from the
    # machine operands. A disappearing temporary never moves the store.
    pos = [
        ("31 c0 89 41 04 8b 41 08 c3", "mem32[rcx+4]=0", 2),
        ("31 c0 48 89 11 66 89 41 04 8b 41 08 c3", "mem16[rcx+4]=0", 5),
        ("b8 ff ff ff ff 48 89 41 04 8b 41 08 c3", "mem64[rcx+4]=0xffffffff", 5),
        ("b8 34 12 00 00 88 61 04 8b 41 08 c3", "mem8[rcx+4]=18", 5),
    ]
    keep = [
        ("31 c0 48 89 11 89 41 08 0f 94 41 0c 8b 41 08 c3", "xor eax"),  # live flags
        ("31 c0 48 89 11 89 41 08 89 41 0c 8b 41 08 c3", "[rcx+12]=eax"),
        ("31 c0 48 89 11 89 41 08 8b 51 1c c3", "[rcx+8]=eax"),  # return register
        ("85 d2 74 02 31 c0 89 41 04 8b 41 08 c3", "[rcx+4]=eax"),  # skipped clear
        ("31 c0 89 41 04 89 51 08 44 89 41 0c 8b 41 08 c3", "[rcx+4..12]=eax,edx,r8d"),
        ("31 c0 8b 54 81 10 89 41 04 8b 41 08 c3", "[rcx+4]=eax"),  # address use
        ("31 c0 89 41 04 31 d2 e8 04 00 00 00 8b 41 08 c3 c3", "[rcx+4]=eax"),  # call
        ("ba 08 00 00 00 44 89 c0 89 11 89 d0 c3", "return edx"),
    ]
    data, ips = program([b"\xc3"]+[bytes.fromhex(x[0]) for x in pos+keep])
    path.write_bytes(data)
    results = session(exe, path, [f"explain {ip:x} 128" for ip in ips[1:]])
    commands = []
    for i, (code, want, offset) in enumerate(pos):
        body = results[i].splitlines()
        assert want in body, (code, body)
        page = body.index(want)
        ip = ips[1+i]
        commands.extend([f"asm func:{ip:x} 128", f"explain detail=full {ip:x} 128",
                         f"explain {ip:x} 1 {page}", "asm @1 1",
                         f"asm func:{ip:x} 128", f"explain detail=full {ip:x} 128"])
    raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30)
    replies = list(map(json.loads, raw.splitlines()))
    assert len(replies) == len(commands)
    for i, (code, want, offset) in enumerate(pos):
        assembly, full, page, at, again, detailed = replies[6*i:6*i+6]
        assert assembly == again and full == detailed, code
        assert page["lines"][0]["text"] == want
        assert page["lines"][0]["rva"] == at["lines"][0]["rva"] == ips[1+i]+offset
        assert at["lines"][0]["text"].startswith("mov "), at
    for (code, want), result in zip(keep, results[len(pos):]):
        assert want in result, (code, result)


def check_byte_literals(exe, path):
    value = "48 b8 41 42 43 44 45 46 47 48 "
    store = "48 89 01 c3"
    show = [
        (value+store, [b"ABCDEFGH"]),
        (value+"48 89 11 48 89 41 08 c3", [b"ABCDEFGH"]),
        (value+"89 01 8b 41 08 c3", [b"ABCD"]),  # only the bytes actually written
        ("c7 01 54 45 53 54 c3", [b"TEST"]),
        ("c7 01 61 5c 22 64 c3", [b'a\\"d']),
        ("c7 01 41 42 43 44 89 51 04 c7 41 08 45 46 47 48 c3", [b"ABCD", b"EFGH"]),
        ("c7 01 69 6e 63 6c c7 41 03 6c 75 64 65 c6 41 07 00 c3", [b"incl", b"lude"]),
        ("48 8b 01 c7 00 61 62 63 64 c3", [b"abcd"]),
    ]
    keep = [
        value+"48 01 d0 c3",          # arithmetic
        value+"89 01 c3",             # full register survives a narrow store
        value+"48 89 04 01 c3",       # address calculation
        value+"48 0f c8 "+store,      # byte swap
        value+"b4 01 "+store,         # partial overwrite
        value+"48 85 c0 "+store,      # other use first
        value+"85 d2 75 03 "+store,   # conditional
        "85 d2 74 0a "+value+store,   # bypassed assignment
        "81 01 54 45 53 54 c3",       # read-modify-write
        "c7 01 61 0a 22 64 c3",       # control character
        "c7 01 61 62 63 00 c3",       # no guessed terminator
        "c7 01 31 32 33 34 c3",       # digit pattern
    ]
    items = show+[(raw, []) for raw in keep]
    data, ips = program([b"\xc3"]+[bytes.fromhex(code) for code, _ in items])
    path.write_bytes(data)
    replies = session(exe, path, [session_row(cmd, f"{ip:x} 128") for ip in ips[1:]
                                  for cmd in ("explain detail=full", "explain", "asm func:", "explain detail=full", "explain")])
    for i, (raw, want) in enumerate(items):
        detail, body, listing, again, repeat = replies[5*i:5*i+5]
        assert body == repeat and detail == again and 'b"' not in detail+listing, (raw, body, detail)
        actual = [ast.literal_eval(x) for x in re.findall(r'b"(?:[^"\\]|\\[\\"])*"', body)]
        assert actual == want, (raw, body)
        if want == [b"incl", b"lude"]:
            assert 'mem32[arg1 + 3] = b"lude"' in body and "mem8[arg1 + 7] = 0" in body


def check_all_bytes(exe, path):
    # Independently enumerate every possible input byte. Look for false
    # uniqueness across signed comparisons, masked tests and low-bit uses.
    rng = random.Random(672003)
    cases = []

    def signed(x):
        return x - 256 if x >= 128 else x

    for cc in (2, 3, 4, 5, 6, 7, 12, 13, 14, 15):
        for _ in range(64):
            first = rng.randrange(256)
            second = rng.choice([first, rng.randrange(256)])
            mask = rng.choice([1, 3, 7, 15, 63, 128, 255])
            # CMP DL, k; Jcc out; TEST DL, bits; Jcc out; MOVZX; AND.
            invert = rng.getrandbits(1)
            tail = bytes.fromhex("0f b6 d2 81 e2")+mask.to_bytes(4, "little")+bytes.fromhex("8b 44 91 08 c3")
            code = bytes([0x80, 0xfa, first, 0x70+cc, 5+len(tail),
                          0xf6, 0xc2, second, 0x74+invert, len(tail)])+tail+bytes.fromhex("31 c0 c3")
            outputs = set()
            for x in range(256):
                branch = {2: x < first, 4: x == first, 6: x <= first,
                          12: signed(x) < signed(first), 14: signed(x) <= signed(first)}
                if branch[cc & ~1] != bool(cc & 1):
                    continue
                if bool(x & second) == bool(invert):
                    continue
                outputs.add(8+4*(x & mask))
            if outputs:
                cases.append((code, outputs))

    data, ips = program([b"\xc3"]+[code for code, _ in cases])
    path.write_bytes(data)
    results = session(exe, path, [f"fields {ip:x}" for ip in ips[1:]])
    precise = dynamic = bounded = 0
    for (code, outputs), field in zip(cases, results):
        if "rdx*4" in field:
            dynamic += len(outputs) > 1
            if "offset in" in field:
                offsets = re.search(r"\(offset in \{([^}]+)\}\)", field)
                assert offsets, field
                values = {int(x, 0) for x in offsets[1].split(", ")}
                assert outputs <= values and 2 <= len(values) <= 4, (code.hex(), outputs, field)
                bounded += 1
            continue
        assert len(outputs) == 1 and field == f"arg1+0x{next(iter(outputs)):x} read32", (code.hex(), outputs, field)
        precise += 1
    assert precise and dynamic and precise + dynamic == len(cases), (precise, dynamic, len(cases))
    assert bounded


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        image = Path(tmp)/"values.dll"
        check_edges(sys.argv[1], image)
        check_stores(sys.argv[1], image)
        check_byte_literals(sys.argv[1], image)
        check_all_bytes(sys.argv[1], image)
