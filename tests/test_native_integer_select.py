"""Compare integer choices to their encoded x64 semantics without executing the fixtures."""
from itertools import product
from pathlib import Path
import random
import re
import struct
import sys
import tempfile

from test_native_query import program
from test_native_state_dispatch import listing, query


def guarded(raw):
    data = bytes.fromhex(raw)
    return bytes.fromhex("48 85 c9 74") + bytes([len(data)+2]) + data + bytes.fromhex("89 02 c3")


def count_memory(exe, path):
    samples = []
    widths = {
        8: ("", "al", "dl", "b000"),
        16: ("66", "ax", "dx", "66b80000"),
        32: ("", "eax", "edx", "b800000000"),
        64: ("48", "rax", "rdx", "48c7c000000000"),
    }
    for n, m, initial, minus, sub in product(widths, widths, ("same", "copy", "zero"), (0, 1), (0, 1)):
        prefix, dst, src, zero = widths[m]
        byte = m == 8
        cmp = widths[n][0] + ("80" if n == 8 else "83") + "790801"
        copy = prefix + ("88" if byte else "89") + "d0"
        move = {"same": "", "copy": copy, "zero": zero}[initial]
        op = prefix + ("80" if byte else "83") + ("d8" if sub else "d0") + ("ff" if minus else "00")
        samples.append((cmp+move+op, n, m, initial, dst, src, minus, sub))
    blob, entries = program([guarded(item[0]) for item in samples])
    path.write_bytes(blob)
    replies = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, n, m, initial, dst, src, minus, sub), reply in zip(samples, replies):
        line = listing(reply).splitlines()[1].strip()
        value = f"mem{n}[rcx+8]"
        condition = f"({value} != 0)" if minus else f"(!{value})"
        assert line.endswith(condition) and line.count("[") == 1, (code, line)
        left = line.removesuffix(condition)
        forms = {"same": (dst+"+=", dst+"-="), "copy": (dst+"="+src+"+", dst+"="+src+"-"),
                 "zero": (dst+"=", dst+"=-")}[initial]
        assert left in forms, (code, line)
        for x, old in product((0, 1, (1 << n)-1), (0, 1, (1 << m)-1)):
            operand = 0 if initial == "zero" else old
            observed = int(x != 0) if minus else int(x == 0)
            shown = operand + (-observed if left == forms[1] else observed)
            summand = -minus + int(x < 1)
            actual = operand + (-summand if sub else summand)
            assert shown % (1 << m) == actual % (1 << m), (code, line)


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


def call_results(exe, path):
    # The MOV is the result receiver. Leave it available for both the
    # function listing and a one-line query at the physical CALL address.
    for prefix, suffix, helper, copied, result, out, width in [
        ("89d1", "4189c0 41f7d8 440f48c0 448902 c3", "8d4101 c3", "r8d", "eax", "r8d", 32),
        ("89d1", "4189c0 41f7d8 410f49c0 8902 c3", "8d4101 c3", "r8d", "eax", "eax", 32),
        ("4889d1", "4989c0 49f7d8 4c0f48c0 4c8902 c3", "488d4101 c3", "r8", "rax", "r8", 64),
    ]:
        start, end = bytes.fromhex(prefix), bytes.fromhex(suffix)
        after = len(start)+5
        dest = (after+len(end)+15) & ~15
        caller = start+b"\xe8"+struct.pack("<i", dest-after)+end
        image, (entry, target) = program([caller, bytes.fromhex(helper)])
        assert target == entry+dest
        path.write_bytes(image)
        site = entry+len(start)
        focus = f"explain call:rva:{site:x} 1"
        commands = [focus, "next", "calls entry 8", "explain entry 64", "explain detail=full entry 64",
                    "asm func:entry 64", focus, "next", "asm @1 2"]
        first, second, calls, whole, detail, raw, again, following, pair = query(exe, path, commands)
        assert first == again and following == second
        assert [row["rva"] for row in calls["lines"]] == [site]
        for line in (first["lines"][0]["text"], listing(whole).splitlines()[0]):
            assert line.startswith(f"{copied}=sub_{target:x}(") and line.endswith("."+result), line
        suffix_text = f"{out}=u{width}(abs(i{width}({copied})))"
        assert listing(whole).splitlines()[1] == second["lines"][0]["text"] == suffix_text
        assert second["lines"][0]["rva"] == pair["lines"][0]["rva"] == entry+after+3
        assert [x["text"].split()[0] for x in pair["lines"]] == ["neg", "cmovs" if out==copied else "cmovns"]
        assert "cmovs" in listing(raw) or "cmovns" in listing(raw)
        assert "abs(" not in listing(detail)


def conditional_moves(exe, path):
    # Read the predicate once. Every physical source of a CMOV still
    # appears, including repeated reads of the same address.
    good = [
        ("a8 01 480f45542438 4c0f45442430", "cmov(al & 1) rdx=[rsp+56],r8=[rsp+48]"),
        ("4885c9 4d0f45d0 410f45d1", "cmov(rcx) r10=r8,edx=r9d"),
        ("a8 01 480f445108 4c0f444108", "cmov(!(al & 1)) rdx=[rcx+8],r8=[rcx+8]"),
        ("4885c9 480f4454f3e0", "cmov(!rcx) rdx=[rbx+rsi*8-32]"),
        ("4883f9ff 480f4c542438 4c0f4c442430", "cmov(i64(rcx) < -1) rdx=[rsp+56],r8=[rsp+48]"),
        ("6685c9 660f4503 660f455304", "cmov(cx) ax=[rbx],dx=[rbx+4]"),
        ("84c9 0f4403 4c0f444b04", "cmov(!cl) eax=[rbx],r9=[rbx+4]"),
        ("4885c0 480f4403 480f445308", "cmov(!rax) rax=[rbx],rdx=[rbx+8]"),
        ("4183f804 480f44542438", "cmov(r8d == 4) rdx=[rsp+56]"),
        ("85c9 0f49c3 440f49ca", "cmov(i32(ecx) >= 0) eax=ebx,r9d=edx"),
    ]
    relations = {2: ("u", "<"), 3: ("u", ">="), 4: ("", "=="), 5: ("", "!="),
                 6: ("u", "<="), 7: ("u", ">"), 12: ("i", "<"), 13: ("i", ">="),
                 14: ("i", "<="), 15: ("i", ">")}
    for bits, cmp, a, b in [(8, "38d1", "cl", "dl"), (16, "6639d1", "cx", "dx"),
                            (32, "39d1", "ecx", "edx"), (64, "4839d1", "rcx", "rdx")]:
        for cc, (sign, op) in relations.items():
            lhs, rhs = (f"{sign}{bits}({a})", f"{sign}{bits}({b})") if sign else (a, b)
            ins = f"0f4{cc:x}"
            good.append((cmp+f" 45{ins}c1 45{ins}d3 {ins}c3",
                         f"cmov({lhs} {op} {rhs}) r8d=r9d,r10d=r11d,eax=ebx"))
    bad = [
        "4885c9 490f45d0 480f45c2",           # source overwritten
        "4885c9 480f4513 480f4502",           # address overwritten
        "4885c9 480f4513 480f4504d3",         # index overwritten
        "4885c9 410f45d1 4c0f4502",           # address uses a wider alias
        "4885c9 0f45d1 660f45d3",             # two writes to the same register
        "85d2 7407 4885c9 480f4513 480f4503", # entry between moves
        "4885c9 480f4513 480f4503 0f92c0",    # later SETcc
        "4885c9 480f4513 480f4503 11d0",      # later ADC
        "4885c9 480f4513 480f4403",           # opposite outcomes
        "4885c9 67480f4513",                  # address size
        "4885c9 64480f4513",                  # segment override
        "4885c9 480f4515 00000000",           # RIP-relative reference
        "483903 480f4513 480f4503",           # memory comparison
    ]
    blob, entries = program([guarded(code) for code, _ in good] + [guarded(code) for code in bad])
    path.write_bytes(blob)
    rows = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, expected), row in zip(good, rows):
        text = listing(row)
        assert text.splitlines()[1].strip() == expected, (code, expected, text)
    for code, row in zip(bad, rows[len(good):]):
        text = listing(row)
        assert "cmov(" not in text and "cmov" in text, (code, text)
    commands = ["explain entry 64", "explain detail=full entry 64", "asm func:entry 64"]
    compact, detail, raw = query(exe, path, commands)
    assert listing(compact) == listing(rows[0])
    assert listing(detail).count("cmovnz") == listing(raw).count("cmovnz") == 2
    assert query(exe, path, commands[::-1])[::-1] == [compact, detail, raw]
    page, sequence = query(exe, path, ["explain entry 1 1", "asm @1 3"])
    assert page["lines"][0]["rva"] == sequence["lines"][0]["rva"] == entries[0]+5
    assert [x["text"].split()[0] for x in sequence["lines"]] == ["test", "cmovnz", "cmovnz"]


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
        ("83 39 01 19 c0", "eax=-(!mem32[rcx])"),
        ("80 39 01 89 d0 83 d8 00", "eax=edx-(!mem8[rcx])"),
        ("48 83 79 08 01 83 d8 ff", "eax+=(mem64[rcx+8] != 0)"),
        ("3b 14 81 83 d8 ff", "eax+=(u32(edx) >= u32([rcx+rax*4]))"),
        ("48 39 11 19 c0", "eax=-(u64([rcx]) < u64(rdx))"),
        ("66 39 51 04 66 83 d0 00", "ax+=(u16([rcx+4]) < u16(dx))"),
        ("48 39 d1 49 89 c2 49 83 da ff", "r10=rax+(u64(rcx) >= u64(rdx))"),
        # Capture the old address before the intervening destination copy.
        ("83 38 01 89 d0 83 d0 ff", "eax=edx-(mem32[rax] != 0)"),
        ("83 39 01 b8 00000000 83 d0 00", "eax=(!mem32[rcx])"),
        ("f7 d8 b8 00000000 19 c0", "eax=-(eax != 0)"),
        # EAX clears the high half. RAX+5 can then be larger than UINT32_MAX.
        ("41 83 f9 25 19 c0 48 83 c0 05", "rax=(u32(r9d) < 37 ? 0x100000004 : 5)"),
        ("48 f7 d8 48 19 c0 f7 d0 48 83 e0 03", "rax=(!rax ? 3 : 0)"),
        # Width-specific shift after the mask. Include the five/six-bit count masks.
        ("83 f9 01 19 c0 c1 e8 1f", "eax=(!ecx)"),
        ("48 83 f9 01 48 19 c0 48 c1 e8 3c", "rax=(!rcx ? 15 : 0)"),
        ("83 f9 01 19 c0 c1 e0 24", "eax=(!ecx ? 0xfffffff0 : 0)"),
        ("83 f9 01 19 c0 c1 f8 04", "eax=-(!ecx)"),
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
        ("83 f9 01 19 c0 c1 e8 20 0f 92 c2", "sbb"),    # zero-effective shift preserves CF
        ("83 f9 01 19 c0 c1 e8 01 0f 92 c2", "shr"),    # shift flags escape
        ("83 f9 01 19 c0 ff c1 0f 92 c2", "sbb"),       # INC preserves CF
        ("83 f9 01 19 c8", "sbb"),                       # different register
        ("64 83 39 01 19 c0", "sbb"),                    # segment base
        ("67 83 39 01 19 c0", "sbb"),                    # different address width
        ("83 3d 00000000 01 19 c0", "sbb"),              # RIP-relative
        ("83 39 00 19 c0", "sbb"),                       # constant CF, still a load
        ("83 39 01 8b 02 19 c0", "sbb"),                 # second load
        ("83 39 01 48 89 d0 19 c0", "sbb"),              # width mismatch
        ("83 39 01 89 d1 19 c0", "sbb"),                 # another destination
        ("85 d2 74 03 83 39 01 89 d0 19 c0", "sbb"),     # jump into copy
        ("85 d2 74 05 83 39 01 89 d0 19 c0", "sbb"),     # jump past copy
        ("83 39 01 89 d0 19 c0 0f 92 c2", "sbb"),        # final flags live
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

    commands = ["explain entry 64", "explain detail=full entry 64", "asm func:entry 64"]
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
        count_memory(executable, path)
        masks(executable, path)
        cases(executable, path)
        call_results(executable, path)
        conditional_moves(executable, path)
