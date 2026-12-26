"""Compare integer choices to their encoded x64 semantics without executing the fixtures."""
from itertools import product
from pathlib import Path
import random
import re
import sys
import tempfile

from test_native_query import program
from test_native_state_dispatch import listing, query


def guarded(raw):
    data = bytes.fromhex(raw)
    return bytes.fromhex("48 85 c9 74") + bytes([len(data)+2]) + data + bytes.fromhex("89 02 c3")


def masks(exe, path):
    rng = random.Random(317)
    cases = []
    for bits, op, inverted, sub in product((8, 16, 32, 64), (4, 1, 6), (False, True), (False, True)):
        prefix = {8: "", 16: "66", 32: "", 64: "48"}[bits]
        dest = {8: "al", 16: "ax", 32: "eax", 64: "rax"}[bits]
        head = "41 83 f9 25 " + prefix + ("18 c0" if bits == 8 else "19 c0")
        if inverted:
            head += prefix + ("f6 d0" if bits == 8 else "f7 d0")
        immediate = prefix + ("80" if bits == 8 else "83")
        modulus = 1 << bits
        for _ in range(8):
            # The two immediates differ so neither final value is zero.
            k, bias = rng.randrange(41, 96), rng.randrange(2, 31)
            code = head + immediate + f"{0xc0+8*op:02x}{k:02x}" + immediate + ("e8" if sub else "c0") + f"{bias:02x}"
            outcomes = []
            for x in [0, 36, 37, 38, 0xffffffff]:
                mask = -int(x < 37)
                if inverted:
                    mask = ~mask
                value = {4: mask & k, 1: mask | k, 6: mask ^ k}[op]
                outcomes.append((value + (-bias if sub else bias)) % modulus)
            cases.append((code, dest, modulus, outcomes))
    blob, entries = program([guarded(c[0]) for c in cases])
    path.write_bytes(blob)
    results = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, dest, modulus, expected), answer in zip(cases, results):
        text = listing(answer)
        match = re.fullmatch(r"if \(rcx\) \{\n "+dest+r"=\(u32\(r9d\) < 37 \? (\S+) : (\S+)\)\n \[rdx\]=eax\n\}\nret", text)
        assert match, (code, text)
        yes, no = (int(s, 0) % modulus for s in match.groups())
        assert [yes, yes, no, no, no] == expected, (code, text)


def cases(exe, path):
    good = [
        ("89 c8 f7 d8 0f 48 c1", "eax=u32(abs(i32(ecx)))"),
        ("48 89 c8 48 f7 d8 48 0f 48 c1", "rax=u64(abs(i64(rcx)))"),
        ("89 c8 f7 d8 0f 49 c8 89 c8", "ecx=u32(abs(i32(ecx)))"),
        ("f7 d9 19 c0", "eax=-(ecx != 0)"),
        ("66 f7 d9 66 19 c0", "ax=-(cx != 0)"),
        ("f6 d8 18 c0", "al=-(al != 0)"),
        ("f7 d8 19 c0 f7 d0 83 e0 05", "eax=(!eax ? 5 : 0)"),
        ("83 f9 01 19 c0 f7 d0 83 e0 03 83 c0 05", "eax=(!ecx ? 5 : 8)"),
        ("83 f9 01 83 d8 ff", "eax+=(ecx != 0)"),
        ("83 f9 01 83 d0 ff", "eax-=(ecx != 0)"),
        ("83 f9 06 83 d0 00", "eax+=(u32(ecx) < 6)"),
        ("39 d1 83 d8 00", "eax-=(u32(ecx) < u32(edx))"),
        ("39 d1 83 d8 ff", "eax+=(u32(ecx) >= u32(edx))"),
        ("80 fc ff 19 c0", "eax=-(u8(ah) < 255)"),
        # EAX clears the high half. RAX+5 can then be larger than UINT32_MAX.
        ("41 83 f9 25 19 c0 48 83 c0 05", "rax=(u32(r9d) < 37 ? 0x100000004 : 5)"),
        ("48 f7 d8 48 19 c0 f7 d0 48 83 e0 03", "rax=(!rax ? 3 : 0)"),
    ]
    bad = [
        ("89 c8 f7 d8 0f 48 c2", "cmovs"),               # different positive source
        ("89 c8 f7 d8 0f 49 c8", "cmovns"),              # negated temporary still used
        ("89 c8 f7 d8 48 0f 48 c1", "cmovs"),            # wider result
        ("89 c8 f7 d8 0f 48 01", "cmovs"),               # unconditional memory access
        ("89 c8 f7 d8 0f 48 c1 0f 92 c2", "cmovs"),     # NEG flags still read
        ("85 d2 74 02 89 c8 f7 d8 0f 48 c1", "cmovs"),  # enter at NEG
        ("85 d2 74 04 89 c8 f7 d8 0f 48 c1", "cmovs"),  # enter at CMOV
        ("85 d2 74 03 83 f9 01 19 c0", "sbb"),          # enter at SBB
        ("f7 d8 19 d2 8b 08", "sbb"),                    # negated address used
        ("f7 d8 18 c0", "sbb"),                          # NEG affected more than AL
        ("f6 dc 18 c0", "sbb"),                          # AH is live
        ("83 f9 01 19 c0 0f 92 c2", "sbb"),             # borrow observed
        ("83 f9 01 19 c0 ff c1 0f 92 c2", "sbb"),       # INC preserves CF
        ("83 f9 01 19 c8", "sbb"),                       # different register
        ("83 39 01 19 c0", "sbb"),                       # compared load
        ("83 f9 01 83 1a 00", "sbb"),                    # memory update
        ("83 f9 01 83 d0 02", "adc"),                    # non-unit update
    ]
    blob, entries = program([guarded(code) for code, _ in good + bad])
    path.write_bytes(blob)
    results = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (raw, item), reply in zip(good+bad, results):
        text = listing(reply)
        assert item in text, (raw, item, text)

    # The mathematical absolute value fits the unsigned register even
    # when the signed negation wrapped (the most negative input).
    for width in (32, 64):
        sign = 1 << (width-1)
        for x in (0, 1, sign-1, sign, sign+1, 2*sign-1):
            negated = -x % (2*sign)
            actual = x if negated & sign else negated
            assert actual == abs(x-2*sign if x >= sign else x)

    commands = ["explain entry 64", "decompile entry 64", "function-asm entry 64"]
    brief, detail, raw = query(exe, path, commands)
    assert "abs(" in listing(brief) and "cmovs" in listing(detail) and "cmovs" in listing(raw)
    assert query(exe, path, commands[::-1])[::-1] == [brief, detail, raw]
    pages = query(exe, path, ["explain entry 2", "next", "next"])
    assert "\n".join(r["text"] for p in pages for r in p["lines"]) == listing(brief), pages
    assert [v.get("next_skip") for v in pages] == [2, 4, None]
    assert all(v["lines"][0]["rva"] in {x["rva"] for x in raw["lines"]} for v in pages)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"integer-select.dll"
        executable = Path(sys.argv[1]).resolve()
        masks(executable, path)
        cases(executable, path)
