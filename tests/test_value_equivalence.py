"""Executable-free differential checks for the ordered integer projection."""
import itertools
import json
import operator
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_native_object_transfers import Orders


OPS = {"01": ("+", operator.add), "29": ("-", operator.sub), "21": ("&", operator.and_),
       "09": ("|", operator.or_), "31": ("^", operator.xor)}


def reference(opcode, a, b, bits):
    # Model MOV then the machine operation one byte at a time. Keep CF
    # for ADD/SUB and ZF for the branch consumers in the fixture.
    value = carry = 0
    for shift in range(0, bits, 8):
        left, right = (a >> shift) & 255, (b >> shift) & 255
        if opcode == "01":
            byte = left + right + carry
        elif opcode == "29":
            byte = left - right - carry
        elif opcode == "21":
            byte = left & right
        elif opcode == "09":
            byte = left | right
        else:
            byte = left ^ right
        carry = int(byte < 0 or byte > 255)
        value |= (byte & 255) << shift
    return value, bool(carry), value == 0


def verify(exe, root):
    image = Orders()
    checks = {}
    for bits, prefix in [(32, ""), (64, "48 ")]:
        for opcode in OPS:
            for flags in (False, True):
                if flags and opcode not in ("01", "29"):
                    continue
                suffix = "0f 92 c1 " if flags else ""
                where = image.add(f"{prefix}89 c8 {prefix}{opcode} d0 {suffix}{prefix}89 03 c3")
                checks[where] = bits, opcode, flags
    branch = image.add("48 89 ca 85 ff 74 05 48 01 d3 eb 03 48 01 d6 48 89 fa 48 89 33 c3")
    multi = "48 89 ca 48 31 c9 48 01 d3 48 31 d6 "
    saved = image.add(multi+"48 89 fa 48 89 33 c3")
    partial = image.add(multi+"40 88 fa 48 89 33 c3")
    trap = image.add(multi+"48 8b 39 48 89 fa 48 89 33 c3")
    frame = "48 83 ec 28 48 89 4c 24 10 48 31 c9 "
    reads = "85 ff 74 07 48 8b 54 24 10 eb 05 48 8b 74 24 10 48 83 c4 28 c3"
    slot = image.add(frame+reads)
    blocked = [image.add(frame+effect+reads) for effect in
               ("88 44 24 17 ", "48 8d 54 24 10 ", "48 89 08 ", "e8 00 00 00 00 ")]
    live = image.add("48 8b 01 48 01 c2 0f 92 c1 48 89 13 c3")
    adc = image.add("48 8b 01 48 11 c2 48 89 13 c3")
    cases = [image.add(code) for code in (
        "85 c9 74 01 c3 c3",
        "85 c9 74 01 c3 c2 08 00",
        "85 c9 74 05 85 d2 74 01 c3 c3",
        "48 8b 01 48 39 d0 75 04 48 89 03 c3 48 89 06 c3",
        "48 8b 01 39 d0 75 04 48 89 03 c3 48 89 06 c3",
        "48 8b 01 48 89 03 48 89 06 c3",
        "48 8b 01 48 89 00 48 89 06 c3",
        "48 8b 01 48 8b 14 f8 48 89 03 c3",
        "48 8b 01 48 8b 14 c0 48 89 03 c3",
        "48 8b 01 48 89 d6 48 89 03 c3",
        "0f b6 01 8d 74 57 08 48 89 03 c3",
        "0f be 01 8d 74 47 08 48 89 03 c3",
    )]
    guarded = image.add("48 39 c2 74 08 48 89 d1 e8 00 01 00 00 c3")
    two_calls = image.add("48 39 c2 74 0d 48 89 d1 e8 00 01 00 00 e8 05 01 00 00 c3")
    path = root/"values.dll"
    image.write(path)

    def rows(pc):
        raw = subprocess.check_output([exe, path, "--explain="+hex(pc), "--detail=full",
                                       "--source-map=full", "--json"])
        return [(t.strip(), [int(x, 16)-pc for x in s]) for r in json.loads(raw)["lines"]
                for t, s in zip(r["text"].splitlines(), r["src"], strict=True)]

    count = 0
    for pc, (bits, opcode, flags) in checks.items():
        text, src = rows(pc)[0]
        assert src == [0, 2 if bits == 32 else 3], (pc, text, src)
        reg = "e" if bits == 32 else "r"
        if flags:
            match = re.fullmatch(fr"{reg}ax,flags=(add|sub)\({reg}cx,{reg}dx\);", text)
            assert match, text
            symbol = {"add": "+", "sub": "-"}[match[1]]
        else:
            match = re.fullmatch(fr"{reg}ax={reg}cx([-+&|^]){reg}dx;", text)
            assert match, text
            symbol = match[1]
        apply = dict(OPS.values())[symbol]
        limit = 1 << bits
        values = [0, 1, 255, 256, limit//2-1, limit//2, limit-1, limit, limit+1, (1 << 64)-1]
        for a, b in itertools.product(values, repeat=2):
            expected, cf, zf = reference(opcode, a, b, bits)
            value = apply(a % limit, b % limit)
            assert value % limit == expected
            if flags:
                assert (not 0 <= value < limit) == cf and (value % limit == 0) == zf
            count += 1
    assert ("rbx+=rcx;", [0, 7]) in rows(branch) and ("rsi+=rcx;", [0, 12]) in rows(branch)
    assert ("v0=rdx=rcx;", [0]) in rows(saved) and ("rsi^=v0;", [0, 9]) in rows(saved)
    assert ("v0=[rsp+$10]=rcx;", [4]) in rows(slot) and ("rsi=v0;", [4, 23]) in rows(slot)
    for at in (partial, trap, *blocked):
        body = rows(at)
        assert body and not any("v0" in t for t, _ in body), (at, body)
    assert ("rdx,flags=add(rdx,rax);", [3]) in rows(live)
    assert ("rax=[rcx];", [0]) in rows(adc) and "adc" in rows(adc)[1][0]
    exit_, imm, many, cmp, low, put, aliased, lookup, same, mixed, ext, depends = map(rows, cases)
    assert ("if(!ecx) ret();", [0, 2, 5]) in exit_
    for split in (imm, many):
        assert "goto L" in split[0][0] and split[-1][0].startswith("L"), split
    assert cmp[0] == ("if((rax=[rcx])==rdx){", [0, 3, 6]) and low[0] == ("rax=[rcx];", [0])
    assert put[0] == ("[rbx]=rax=[rcx];", [0, 3]) and aliased[0] == ("rax=[rcx];", [0])
    assert lookup[0] == ("rdx=[(rax=[rcx])+rdi*8];", [0, 3]) and same[0] == ("rax=[rcx];", [0])
    assert mixed[0] == ("rax,rsi=[rcx],rdx;", [0, 3])
    assert ext[0] == ("eax,esi=u8([rcx]),rdi+rdx*2+$8;", [0, 3]) and depends[0][1] == [0]
    action, source = rows(guarded)[0]
    assert action.startswith("if(") and " call(" in action and source == [0, 3, 5, 8]
    assert rows(two_calls)[0][0].endswith("{") and sum("call(" in s for s, _ in rows(two_calls)) == 2
    for at in cases[:3]+[guarded]:
        whole = rows(at)
        for skip in range(len(whole)):
            reply = json.loads(subprocess.check_output([exe, path, "--explain="+hex(at), "--detail=full",
                               "--source-map=full", "--json", "--native-limit=1", "--native-skip="+str(skip)]))
            assert reply["lines"][0]["text"].strip() == whole[skip][0]
            assert [int(pc, 16)-at for pc in reply["lines"][0]["src"][0]] == whole[skip][1]
    print(count, "integer cases verified")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        verify(Path(sys.argv[1]).resolve(), Path(folder))
