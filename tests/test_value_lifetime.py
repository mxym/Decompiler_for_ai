"""Cross-block assignments. Check source addresses and compare the projected
branch/flag expressions with independent x64 models. No fixture is executed.
"""
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_native_object_transfers import Orders


def decompile(exe, image, path, entries):
    image.write(path)
    requests = "".join(f"explain detail=full {pc:#x} 200\n" for pc in entries)
    replies = subprocess.check_output([exe, path, "--session", "--json", "--source-map=full"],
                                      input=requests.encode())
    result = {}
    for pc, raw in zip(entries, replies.splitlines(), strict=True):
        reply = json.loads(raw)
        result[pc] = [(line.strip(), [int(x, 16)-pc for x in sources])
                      for block in reply["lines"]
                      for line, sources in zip(block["text"].splitlines(), block["src"], strict=True)]
    return result


def verify(exe, root):
    image = Orders()
    entries = []

    def add(body):
        entries.append(image.add(body+" 48 89 03 c3"))
        return entries[-1]

    diamond = add("48 89 c8 90 85 ff 74 05 48 f7 d8 eb 03 48 ff c0")
    renamed = image.add("4d 89 c1 45 85 db 74 05 49 f7 d9 eb 03 49 ff c1 4c 89 0b c3")
    entries.append(renamed)
    dead = add("48 89 c8 85 ff 74 05 48 89 d0 eb 03 48 89 f0")
    join = add("48 89 c8 85 ff 74 05 48 ff c7 eb 03 48 ff c3 48 f7 d8")
    moved = add("48 89 c8 49 89 d6 90 48 f7 d8")
    select = add("48 89 c8 90 48 85 ff 90 48 0f 4e c2")
    select32 = add("48 89 c8 90 48 85 ff 90 0f 4e c2")
    narrow = add("48 89 c8 90 f7 d8")
    widen = add("89 c8 90 48 f7 d8")
    neg = add("48 89 c8 48 f7 d8 0f 92 c1")
    imul = add("48 89 c8 48 0f af c2 0f 90 c1")
    shift = add("48 89 c8 0f 1f 00 48 c1 e8 11")
    zero = add("31 c0 48 8d 01 0f 92 c1")
    skip = add("85 ff 74 03 48 89 c8 48 f7 d8")
    blocked = [add("48 89 c8 "+code) for code in (
        "85 ff 74 05 48 89 d1 eb 03 48 ff c3 48 f7 d8",  # one arm overwrites the input
        "85 ff 74 05 48 8b 16 eb 03 48 ff c3 48 f7 d8",  # one arm can fault
        "85 ff 74 05 48 89 d0 eb 03 48 89 c3",           # one arm observes the old value
        "85 ff 74 05 48 89 d0 eb 03 66 89 f0",           # partial kill
        "48 8b 32 48 f7 d8",                             # memory access
        "48 85 ff 48 0f 44 02",                          # CMOV reads memory even if false
        "48 85 c0 48 0f 44 c2",                          # old register needed in predicate
        "90 48 85 ff 90 48 0f 44 ca 48 f7 d8",          # conditional input clobber
        "90 48 85 ff 90 48 0f 44 c0 48 f7 d8",          # both CMOV arms read the same value
        "90 ff d7 48 f7 d8",                             # unknown call
        "0f 1f 00 48 c1 e8 40",                          # masked shift count is zero
        "48 0f 45 ca 48 f7 d8",                          # flags come from outside
        "48 f7 f3 48 f7 d8",                             # division can trap
        "48 89 d4 48 89 e1 48 f7 d8",                    # stack change and input replacement
    )]
    rows = decompile(exe, image, root/"paths.dll", entries)

    def expect(pc, text, src):
        assert (text, src) in rows[pc], (pc, text, rows[pc])

    expect(dead, "rax=rdx;", [0, 7])
    expect(dead, "rax=rsi;", [0, 12])
    expect(join, "rax=-rcx;", [0, 15])
    expect(moved, "rax=-rcx;", [0, 7])
    expect(narrow, "eax=-u32(rcx);", [0, 4])
    expect(widen, "rax=-u64(u32(ecx));", [0, 3])
    expect(neg, "rax,flags=neg64(rcx);", [0, 3])
    expect(imul, "rax,flags=imul64(rcx,rdx);", [0, 3])
    expect(shift, "rax=u64(rcx)>>17;", [0, 6])
    expect(zero, "eax,flags=xor(eax,eax);", [0])
    expect(skip, "rax=-rax;", [7])
    for at in blocked:
        expect(at, "rax=rcx;", [0])

    mask = (1 << 64)-1
    values = [0, 1, 127, 128, 255, 256, (1 << 32)-1, 1 << 32, mask >> 1, 1 << 63, mask-1, mask]
    count = 0
    for pc, dst, src, guard in ((diamond, "rax", "rcx", "edi"), (renamed, "r9", "r8", "r11d")):
        condition, yes, alt, no = rows[pc][:4]
        assert condition[0] == f"if({guard})" + "{" and alt[0] == "} else {", rows[pc]
        expressions = {f"{dst}=-{src};": lambda x: -x, f"{dst}={src}+1;": lambda x: x+1}
        assert yes[1] == [0, 8] and no[1] == [0, 13], rows[pc]
        for x, flag in itertools.product(values, repeat=2):
            branch = bool(flag & 0xffffffff)
            observed = expressions[(yes if branch else no)[0]](x)
            expected = (x ^ mask)+1 if flag % (1 << 32) else x+1
            assert observed & mask == expected & mask
            count += 1
    for pc, bits in ((select, 64), (select32, 32)):
        expect(pc, "flags=test(rdi);", [4])
        expression = next(t for t, src in rows[pc] if src == [0, 8])
        match = re.fullmatch(r"([er]ax)=\(ZF \|\| SF != OF \? ([er]dx) : (rcx|u32\(rcx\))\);", expression)
        assert match, rows[pc]
        for x, y, f in itertools.product(values, repeat=3):
            selected = f == 0 or (f >> 63) != 0
            reg = match[2 if selected else 3]
            result = {"rdx": y, "edx": y & 0xffffffff, "rcx": x, "u32(rcx)": x & 0xffffffff}[reg]
            if match[1] == "eax":
                result &= 0xffffffff
            signed = int.from_bytes(f.to_bytes(8, "little"), "little", signed=True)
            assert result == (y if signed <= 0 else x) % (1 << bits)
            count += 1
    print(count, "branch/value cases verified,", len(blocked), "barriers")



def verify_memory(exe, root):
    pe = Orders()
    entries = []

    def frame(code):
        entries.append(pe.add("48 83 ec 28 "+code+" 90 48 89 03 48 83 c4 28 c3"))
        return entries[-1]

    load = "48 8b 44 24 10"
    store = "48 89 4c 24 10"
    disjoint = "48 89 54 24 18"
    branch = "85 ff 74 07 {} eb 03 48 ff c3 90"
    diamond = frame(f"{load} {branch.format(disjoint)} {load}")
    change = frame(f"{store} {disjoint} {load}")
    narrow = frame("89 44 24 10 "+disjoint+" 8b 44 24 10")
    repeated = frame("48 89 c8 48 8b 16 48 89 c8")
    address = frame("48 8d 44 24 18 48 8b 16 48 8d 44 24 18")
    protected = "48 89 54 24 10 "+store+" "
    arms = "85 ff 74 07 48 89 74 24 10 eb 05 48 89 7c 24 10 48 8b 07"
    killed = frame(protected+arms)
    still_read = [frame(protected+s) for s in (
        arms.replace("89 7c", "8b 7c"),   # one path reloads before overwrite
        arms.replace("89 7c 24 10", "89 7c 24 11"),
        "48 8b 32 "+arms,                # could fault before either kill
        "48 8d 54 24 10 "+arms,          # computed address
        "ff d7 "+arms,                   # can observe the old stack
    )]
    blocked = [frame(f"{load} {effect} {load}") for effect in (
        "48 89 54 24 17",                # partial alias at last byte
        "48 89 54 24 09",                # partial alias at first byte
        "48 89 14 0c",                   # indexed stack write
        "48 89 11",                      # unresolved external store
        "48 8d 54 24 10",                # LEA exposes the slot
        "48 89 e2",                      # explicit stack copy
        "ff d7",
        "48 83 ec 08 48 83 c4 08",       # changed stack epoch
        "48 87 54 24 10",                # read-modify-write
        "66 89 d0",                      # overwrites low word of cached value
        branch.format("48 89 54 24 11"),
    )]
    helpers = [pe.add(code) for code in (
        "8b 02 c3",                       # read only, RAX changed, RCX/RSI preserved
        "b8 16 00 00 00 c3", "c3",
        "48 89 02 c3",                    # external store
        "48 31 c9 c3",                    # clobber result register
        "48 83 c4 08 c3",                 # unbalanced return
        "0f 0b",                          # no normal return
        "80 e1 7f c3",                    # partial change
        "85 c0 74 03 48 ff c1 c3",        # one path changes RCX
    )]
    across = []
    for index, target in enumerate(helpers):
        for prefix, body, offset in (
            ("48 8b 4c 24 30", "48 8b 4c 24 30", 16),
            ("48 89 4c 24 30", "48 8b 4c 24 30", 16),
            ("48 89 f1", "48 89 f1", 14),
        ):
            entry, _ = pe.caller(prefix+" 90", target, "90 "+body+" 90 48 89 0b", wide=True)
            entries.append(entry)
            across.append((index, entry, offset))
    rows = decompile(exe, pe, root/"slots.dll", entries)
    for pc, text, src in (
        (diamond, "rax=[rsp+$10];", [4, 24]), (change, "rax=rcx;", [4, 14]),
        (narrow, "rax=u32(eax);", [4, 13]), (repeated, "rax=rcx;", [4, 10]),
        (address, "rax=rsp+$18;", [4, 12]), (killed, "[rsp+$10]=rdx;", [4]),
        (killed, "[rsp+$10]=rsi;", [9, 18]), (killed, "[rsp+$10]=rdi;", [9, 25]),
    ):
        assert (text, src) in rows[pc], (text, rows[pc])
    for pc in still_read:
        assert ("[rsp+$10]=rcx;", [9]) in rows[pc], rows[pc]
    for pc in blocked:
        reads = [s for t, s in rows[pc] if "[rsp+$10]" in t and "rax" in t]
        assert len(reads) == 2 and 4 in reads[0] and 4 not in reads[1], rows[pc]
    for index, pc, offset in across:
        evidence = [s for _, s in rows[pc] if 4 in s or offset in s]
        assert evidence == ([[4, offset]] if index < 3 else [[4], [offset]]), (index, rows[pc])
    print(len(entries), "stack and reaching-value cases verified")



def verify_expressions(exe, root):
    pe = Orders()
    entries = []

    def add(code):
        entries.append(pe.add(code+" 90 48 89 03 c3"))
        return entries[-1]

    zero = add("31 c0 90 48 85 d2 90 0f 95 c0")
    high = add("31 c0 90 48 85 d2 90 0f 95 c4")
    carry = add("31 c0 0f 95 c0")
    through = "48 89 c8 85 ff 74 05 48 01 c2 eb 03 48 29 c6 "
    complete = add(through+"48 31 c0")
    partial = add(through+"66 31 c0")
    fault = add(through+"48 8b 39 48 31 c0")
    observed = add(through+"48 8b 18 48 31 c0")
    active = add("48 89 c8 90 48 01 c2 48 89 f0 0f 92 c1")
    anchored = add("48 8b 01 90 48 f7 d8")
    once = add("48 8b 01 48 01 c0")
    no_clone = add("48 8b 01 90 48 8d 44 40 08")
    separate_loads = add("48 8b 01 48 8b 3a 48 8d 44 40 08")
    scaled = add("48 8d 04 c9 90 48 8d 34 40 48 89 d0 48 89 33")
    truncate = add("48 8d 0c 00 90 89 c9 48 89 0a")
    sz32 = add("48 89 c8 90 01 c2 48 89 f0 48 89 13")
    sz64 = add("89 c8 90 48 01 c2 48 89 f0 48 89 13")
    cmov = add("48 8b 01 90 48 0f 44 c2")
    other = add("48 8b 01 48 89 f2 48 01 d0")
    chain = add("48 01 f0 90 48 29 d0")
    adc = add("48 29 f0 90 48 11 d0")
    consumer = add("48 01 f0 90 0f 92 c3 90 48 29 d0")
    address = add("89 d0 90 48 8d 44 c1 08")
    lo_byte = add("89 d0 90 0f b6 c0")
    hi_byte = add("89 d0 90 0f b6 c4")
    edge = [add("48 89 c8 "+"90 "*gap+"48 f7 d8") for gap in (63, 64)]
    rows = decompile(exe, pe, root/"expressions.dll", entries)
    for pc, text, src in (
        (zero, "eax=u8(!ZF);", [0, 7]), (high, "eax=0;", [0]),
        (carry, "eax,flags=xor(eax,eax);", [0]),
        (complete, "rdx+=rcx;", [0, 7]), (complete, "rsi-=rcx;", [0, 12]),
        (active, "rdx,flags=add(rdx,rcx);", [0, 4]),
        (anchored, "rax=-mem64[rcx];", [0, 4]), (once, "rax=mem64[rcx]*2;", [0, 3]),
        (no_clone, "rax=(mem64[rcx])*3+$8;", [0, 4]), (cmov, "rax=[rcx];", [0]),
        (separate_loads, "rax=[rcx];", [0]), (scaled, "rsi=(rcx*9)*3;", [0, 5]),
        (truncate, "rcx=u32(rax*2);", [0, 5]), (sz32, "edx+=u32(rcx);", [0, 4]),
        (sz64, "rdx+=u64(u32(ecx));", [0, 3]),
        (other, "rax+=rdx;", [6]), (adc, "rax,flags=sub(rax,rsi);", [0]),
        (consumer, "rax,flags=add(rax,rsi);", [0]),
        (lo_byte, "eax=u8(edx);", [0, 3]), (hi_byte, "eax=u8(ah);", [3]),
        (edge[0], "rax=-rcx;", [0, 66]), (edge[1], "rax=rcx;", [0]),
    ):
        assert (text, src) in rows[pc], (pc, rows[pc])
    assert sum(t.count("[rcx]") for t, _ in rows[no_clone]) == 1
    for pc in (partial, fault, observed):
        assert ("rax=rcx;", [0]) in rows[pc], rows[pc]
    formula = next(t for t, src in rows[chain] if src == [0, 4])
    match = re.fullmatch(r"rax=\(rax([+-])rsi\)([+-])rdx;", formula)
    assert match, formula
    term = next(t for t, src in rows[address] if src == [0, 3])
    scale = re.fullmatch(r"rax=rcx\+u64\(u32\(edx\)\)\*(\d+)\+\$([0-9a-f]+);", term)
    assert scale, term
    count = 0
    modulus = 1 << 64
    values = [0, 1, 255, (1 << 31)-1, 1 << 31, (1 << 32)-1, 1 << 32, (1 << 63)-1, 1 << 63, modulus-1]
    for x, y, z in itertools.product(values, repeat=3):
        a = x + (y if match[1] == "+" else -y)
        result = a + (z if match[2] == "+" else -z)
        assert result % modulus == ((x+y) % modulus-z) % modulus
        projected = x + (y & 0xffffffff)*int(scale[1]) + int(scale[2], 16)
        assert projected % modulus == (x + ((y % (1 << 32)) << 3) + 8) % modulus
        count += 2
    print(count, "arithmetic and addressing cases verified,", len(entries), "fixtures")


def verify_predicates(exe, root):
    pe = Orders()
    entries = []

    def add(code):
        entries.append(pe.add(code+" 48 89 03 c3"))
        return entries[-1]

    branch = "48 89 c8 90 48 83 f8 02 77 05 48 89 d0 eb 03 "
    gate = add(branch+"48 89 f0")
    reverse = add(branch.replace("77", "76")+"48 89 f0")
    rename = add("4d 89 c1 4d 89 ea 49 83 f9 02 76 05 4d 89 d1 eb 03 4d 89 f1")
    partial = add(branch+"66 89 f0")
    fault = add(branch+"48 8b 30")
    active = add(branch+"48 89 f0 0f 92 c1")
    chain = add("48 29 c8 90 48 83 e8 08 48 83 f8 1f 77 05 48 89 d0 eb 03 48 89 f0")
    product = add("89 c8 90 48 0f af c2 48 c1 e8 1d")
    immediate = add("89 c8 90 48 69 c0 39 30 00 00 48 c1 e8 11")
    observed = add("89 c8 90 48 0f af c2 48 c1 e8 1d 0f 92 c1")
    changed = add("89 c8 48 89 f1 48 0f af c2 48 c1 e8 1d")
    default = add("48 89 c8 90 48 85 ff 48 0f 44 c2")
    delayed = add("48 89 c8 90 48 85 ff 4d 89 d1 48 0f 44 c2")
    blocked = add("48 89 c8 48 85 ff 48 89 d1 48 0f 44 c2")
    compare = add("48 89 c8 90 48 85 c0 48 0f 44 c2")
    producer = add("48 8b 01 85 ff 48 01 d0 0f 92 c1")
    consumer = add("48 8b 01 0f 92 c3 48 01 d0 0f 92 c1")
    hidden = add("48 8b 01 85 ff 48 01 d0")
    rows = decompile(exe, pe, root/"branch.dll", entries)
    for pc, text, src in (
        (gate, "if(u64(rcx)<=2){", [0, 4, 8]), (reverse, "if(u64(rcx)>2){", [0, 4, 8]),
        (rename, "if(u64(r8)>2){", [0, 6, 10]), (rename, "r10=r13;", [3]),
        (active, "if(flags=cmp(u64(rcx),2);CF || ZF){", [0, 4, 8]),
        (observed, "asm { shr rax, 0x1D }", [7]), (changed, "eax=ecx;", [0]),
        (default, "rax = (!rdi ? rdx : u64(rcx));", [0, 4, 7]),
        (delayed, "rax = (!rdi ? rdx : u64(rcx));", [0, 4, 10]), (delayed, "r9=r10;", [7]),
        (producer, "rax=[rcx];", [0]), (consumer, "rax=[rcx];", [0]),
        (hidden, "rax=mem64[rcx]+rdx;", [0, 5]),
    ):
        assert (text, src) in rows[pc], (pc, rows[pc])
    for pc in (partial, fault, blocked, compare):
        assert ("rax=rcx;", [0]) in rows[pc], rows[pc]

    def parse(pc, src, pattern):
        text = next(t for t, s in rows[pc] if s == src)
        match = re.fullmatch(pattern, text)
        assert match, text
        return match

    cmp = parse(chain, [0, 4, 8, 12], r"if\(u64\(\(rax-rcx\)-(\d+)\)<=(\d+)\)\{")
    form = r"rax=u64\(u64\(u32\(ecx\)\)\*(rdx|0x[0-9a-f]+)\)>>(\d+);"
    mul = parse(product, [0, 3, 7], form)
    imm = parse(immediate, [0, 3, 10], form)
    assert mul[1] == "rdx"
    modulus = 1 << 64
    data = [0, 1, 2, 7, 8, 9, 31, 32, 39, 40, (1 << 32)-1, 1 << 32, (1 << 63)-1, 1 << 63, modulus-1]
    count = 0
    for x, y in itertools.product(data, repeat=2):
        diff = ((x-y) % modulus-8) % modulus
        # JA takes the else edge. The displayed first arm is fall-through.
        assert ((x-y-int(cmp[1])) % modulus <= int(cmp[2])) == (diff < 31 or diff == 31)
        for op, factor, shift in ((mul, y, 29), (imm, 12345, 17)):
            rhs = y if op[1] == "rdx" else int(op[1], 0)
            shown = ((x & 0xffffffff)*rhs % modulus) >> int(op[2])
            signed_rhs = factor if factor < 1 << 63 else factor-modulus
            assert shown == (((x % (1 << 32))*signed_rhs) & (modulus-1)) // (1 << shift)
        count += 3
    print(count, "predicate and multiply cases verified,", len(entries), "fixtures")


def verify_known_bits(exe, root):
    pe = Orders()
    entries = []

    def add(code):
        entries.append(pe.add(code+" 90 48 89 03 c3"))
        return entries[-1]

    gap = " 85 ff 74 03 48 8b 13 90 "
    masked = add("83 e0 f0"+gap+"83 e0 f8")
    wider = add("83 e0 f8"+gap+"83 e0 f0")
    flags = add("83 e0 f8"+gap+"83 e0 f8 0f 94 c1")
    high = add("48 83 e0 f0"+gap+"83 e0 f8")
    ones = add("83 c8 07"+gap+"83 c8 02")
    write = add("83 e0 f8 85 ff 74 03 48 ff c0 90 83 e0 f8")
    both = add("85 ff 74 05 83 e0 f8 eb 03 83 e0 f0 90 83 e0 fc")
    one = add("85 ff 74 05 83 e0 f8 eb 03 83 e0 fe 90 83 e0 fc")
    narrow = add("89 c8"+gap+"89 c0")
    full = add("48 89 c8"+gap+"89 c0")
    rows = decompile(exe, pe, root/"bits.dll", entries)
    for pc, src in (
        (masked, [0, 11]), (wider, [11]), (flags, [11]), (high, [12]),
        (ones, [0, 11]), (write, [11]), (both, [4, 13]), (both, [9, 13]),
        (one, [13]), (narrow, [0, 10]), (full, [11]),
    ):
        assert src in [s for _, s in rows[pc]], rows[pc]
    for x in range(256):
        for hi in (0, 0xffffffff00000000):
            for pc, redundant in ((masked, 0xfffffff8), (ones, 2), (both, 0xfffffffc)):
                for t, src in rows[pc]:
                    if src[-1:] not in ([11], [13]):
                        continue
                    m = re.fullmatch(r"eax([&|])=(0x[0-9a-f]+);", t)
                    assert m, t
                    value = x | hi
                    if m[1] == "&":
                        shown = value & int(m[2], 0)
                        assert shown == (shown & redundant)
                    else:
                        shown = (value | int(m[2], 0)) & 0xffffffff
                        assert shown == (shown | redundant)
    print("Known bit masks, phi and partial writes verified,", len(entries), "fixtures")


def verify_interleaved(exe, root):
    pe = Orders()
    entries = []

    def add(code):
        entries.append(pe.add(code+" 48 89 03 c3"))
        return entries[-1]

    first = "4c 8d 49 08 48 89 d0 49 83 e1 f8 "
    interleave = add(first+"4c 29 c8")
    renamed = add("4c 8d 41 08 48 89 d0 49 83 e0 f8 4c 29 c0")
    scheduled = add("48 89 d0 90 4c 8d 49 08 90 49 83 e1 f8 4c 29 c8")
    observed = add(first+"48 29 c2 4c 29 c8")
    changed = add(first+"48 89 fa 4c 29 c8")
    fault = add(first+"48 8b 38 4c 29 c8")
    active = add(first+"4c 29 c8 0f 92 c1")
    narrow = add("48 85 ff 48 89 c8 0f 44 c2")
    wide = add("48 85 ff 89 c8 48 0f 44 c2")
    immediate = add("48 85 ff b8 ff ff ff ff 48 0f 45 c2")
    renamed_select = add("4d 85 db 41 b9 07 00 00 00 4d 0f 45 ca")
    partial = add("48 85 ff 66 b8 07 00 48 0f 45 c2")
    memory = add("48 85 ff b8 02 00 00 00 48 0f 45 02")
    rows = decompile(exe, pe, root/"interleaved.dll", entries)
    for pc, text, src in (
        (interleave, "rax=rdx-r9;", [4, 11]), (renamed, "rax=rdx-r8;", [4, 11]),
        (scheduled, "rax=rdx-r9;", [0, 13]), (active, "rax,flags=sub(rdx,r9);", [4, 11]),
        (wide, "rax = (!rdi ? rdx : u64(u32(ecx)));", [0, 3, 5]),
        (narrow, "eax = (!rdi ? edx : u32(rcx));", [0, 3, 6]),
        (immediate, "rax = (rdi ? rdx : u64(u32(-1)));", [0, 3, 8]),
        (renamed_select, "r9 = (r11 ? r10 : u64(u32(7)));", [0, 3, 9]),
        (partial, "ax=7;", [3]), (memory, "eax=2;", [3]),
    ):
        assert (text, src) in rows[pc], (pc, rows[pc])
    for pc in (observed, changed, fault):
        assert ("rax=rdx;", [4]) in rows[pc], rows[pc]

    # Parse the emitted masks and displacements. The reference rounds
    # to the *next* aligned group by division, including wrap to zero.
    mask = (1 << 64)-1
    inputs = [0, 1, 7, 8, 9, (1 << 32)-1, 1 << 32, 1 << 63, mask-8, mask-7, mask]
    count = 0
    for pc, name in ((interleave, "r9"), (renamed, "r8"), (scheduled, "r9"), (active, "r9")):
        line = next(t for t, _ in rows[pc] if t.startswith(name+"="))
        spec = re.fullmatch(name+r"=\(rcx\+\$([0-9a-f]+)\)&0x([0-9a-f]+);", line)
        assert spec, rows[pc]
        off, bits = (int(v, 16) for v in spec.groups())
        for x, y in itertools.product(inputs, repeat=2):
            rhs = (x+off) & bits
            physical = (x//8+1)*8 % (1 << 64)
            assert ((y-rhs) & mask, y < rhs) == ((y-physical) & mask, y < physical)
            count += 1
    for pc in (wide, narrow, immediate, renamed_select):
        expr = rows[pc][0][0]
        arm = re.search(r"u32\((-?\w+)\)", expr)[1]
        for x, y, flag in itertools.product(inputs, inputs, (0, 1)):
            value = x if arm in ("rcx", "ecx") else int(arm)
            shown = (y if expr.startswith(("rax =", "r9 =")) else y % (1 << 32)) if (
                not flag if "!" in expr else flag) else value % (1 << 32)
            seed = {wide: x, narrow: x, immediate: -1, renamed_select: 7}[pc]
            old = seed if pc == narrow else seed & 0xffffffff
            physical = y if flag == (pc in (immediate, renamed_select)) else old
            assert shown == (physical & (0xffffffff if pc == narrow else mask))
            count += 1
    print(count, "interleaved value and condition cases verified,", len(entries), "fixtures")


def verify_guarded(exe, root):
    pe = Orders()
    entries = []

    def add(code):
        entries.append(pe.add(code+" 48 89 03 c3"))
        return entries[-1]

    clear = add("48 85 c0 75 04 31 c0 eb 03 48 89 d0")
    renamed = add("4d 85 db 75 05 45 31 db eb 03 49 89 d3 4c 89 d8")
    padding = add("48 85 c0 75 05 90 31 c0 eb 03 48 89 d0")
    interleaved = add("48 85 c0 75 07 48 ff c7 31 c0 eb 03 48 89 d0")
    known = add("48 83 f8 2a 75 07 b8 2a 00 00 00 eb 03 48 89 d0")
    narrow = add("85 c0 75 04 31 c0 eb 03 48 89 d0")
    narrow_cmp = add("83 f8 2a 75 07 b8 2a 00 00 00 eb 03 48 89 d0")
    inverse = add("48 85 c0 74 04 31 c0 eb 03 48 89 d0")
    partial = add("48 85 c0 75 06 b0 01 31 c0 eb 03 48 89 d0")
    active = add("48 85 c0 75 07 31 c0 0f 92 c1 eb 03 48 89 d0")
    external = add("85 ff 74 05 48 85 c0 75 04 31 c0 eb 03 48 89 d0")
    changed = add("48 85 c0 75 07 48 ff c0 31 c0 eb 03 48 89 d0")
    grouped = add("01 d0 83 e0 f8 83 f8 08 72 06 83 e0 f8 48 ff c7")
    stricter = add("01 d0 83 e0 f8 83 f8 08 72 06 83 e0 f0 48 ff c7")
    path = root/"guards.dll"
    rows = decompile(exe, pe, path, entries)
    for pc, text, src in (
        (clear, "if(rax){", [0, 3, 5]), (padding, "if(rax){", [0, 3, 6]),
        (renamed, "if(r11){", [0, 3, 5]), (known, "if(rax!=42){", [0, 4, 6]),
        (interleaved, "if(!rax){", [0, 3, 8]), (interleaved, "rdi++;", [5]),
        (narrow, "eax=0;", [4]), (narrow_cmp, "eax=42;", [5]),
        (inverse, "eax=0;", [5]), (partial, "eax=0;", [7]),
        (active, "eax,flags=xor(eax,eax);", [5]), (external, "eax=0;", [9]),
        (changed, "eax=0;", [8]), (grouped, "eax=(eax+edx)&0xfffffff8;", [0, 2, 10]),
        (stricter, "eax&=0xfffffff0;", [10]),
    ):
        assert (text, src) in rows[pc], (pc, rows[pc])

    # Inverting the region after the last assignment is removed may not
    # move either the store or an independent instruction onto the wrong arm.
    count = 0
    values = [0, 1, 2, 41, 42, 43, 1 << 32, (1 << 32)+42, 1 << 63, (1 << 64)-1]
    for pc in (clear, renamed, padding, known, interleaved):
        cond = rows[pc][0][0]
        threshold = 42 if pc == known else 0
        dst = "r11" if pc == renamed else "rax"
        assert (dst+"=rdx;", [{clear: 9, renamed: 10, padding: 10, known: 13, interleaved: 12}[pc]]) in rows[pc]
        assert [t for t, _ in rows[pc]][1:5 if pc == interleaved else 3] == (
            ["rdi++;", "} else {", "rax=rdx;", "}"] if pc == interleaved else [dst+"=rdx;", "}"])
        for x, y in itertools.product(values, repeat=2):
            taken = {"if(rax){": bool(x), "if(r11){": bool(x),
                     "if(!rax){": not x, "if(rax!=42){": x != 42}[cond]
            visits = int(taken and pc == interleaved)
            result = y if taken != (pc == interleaved) else x
            assert (result, visits) == (threshold if x == threshold else y, int(not x and pc == interleaved))
            count += 1
    print(count, "guard and direction cases verified,", len(entries), "fixtures")


def verify_address_uses(exe, root):
    pe = Orders()
    entries = []

    def add(code):
        entries.append(pe.add(code+" 48 89 03 c3"))
        return entries[-1]

    shift = add("48 01 c2 48 8d 14 52 48 c1 e2 04 48 89 d0")
    shifted = add("48 01 c2 49 89 f8 48 8d 14 52 48 c1 e2 04 48 89 d0")
    observed = add("48 01 c2 48 89 d1 48 8d 14 52 48 c1 e2 04 48 89 d0")
    active = add("48 01 c2 48 8d 14 52 48 c1 e2 04 0f 92 c1 48 89 d0")
    first = "48 8d 04 f6 "
    use = "4c 8d 3c 86 49 83 c7 0d "
    kill = "4c 89 f8"
    diamond = "85 ff 74 05 48 ff c2 eb 03 48 ff c1 "
    indexed = add(first+use+kill)
    swapped = add(first+"4c 8d 3c b0 49 83 c7 0d "+kill)
    joined = add(first+diamond+use+kill)
    narrow = add("8d 04 f6 "+use+kill)
    displaced = add("48 8d 44 f6 01 "+use+kill)
    alias = add("48 8d 04 c0 4c 8d 3c 80 49 83 c7 0d "+kill)
    independent = add("49 8d 04 c8 90 4c 8d 0c 81 49 83 c1 0b 4c 89 c8")
    induction = add("31 c0 89 c2 83 c0 08 39 c8 72 f7 48 89 d0")
    retained = [
        add(first+diamond.replace("ff c2", "ff c6")+use+kill),
        add(first+"48 89 ce "+use+kill),
        add(first+use+"48 89 c2 "+kill),
        add(first+use+"66 44 89 f8"),
        add(first+use+"48 8b 29 "+kill),
        add(first+use+"45 85 c0 75 05 4c 89 f8 eb 03 48 89 c1"),
    ]
    rows = decompile(exe, pe, root/"address.dll", entries)
    for pc, text, src in (
        (shift, "rdx=u64((rdx+rax)*3)<<4;", [0, 3, 7]),
        (shifted, "rdx=u64((rdx+rax)*3)<<4;", [0, 6, 10]),
        (observed, "rdx+=rax;", [0]), (active, "asm { shl rdx, 0x04 }", [7]),
        (indexed, "r15=(rsi*37)+13;", [0, 4, 8]), (swapped, "r15=(rsi*13)+13;", [0, 4, 8]),
        (joined, "r15=(rsi*37)+13;", [0, 16, 20]), (induction, "eax=0;", [0]),
        (narrow, "r15=(rsi+u64(u32(rsi*9))*4)+13;", [0, 3, 7]),
        (displaced, "r15=(rsi+(rsi*9+$1)*4)+13;", [0, 5, 9]),
        (alias, "r15=((rax*9)*5)+13;", [0, 4, 8]),
        (independent, "r9=(rcx+(r8+rcx*8)*4)+11;", [0, 5, 9]),
    ):
        assert (text, src) in rows[pc], (pc, rows[pc])
    for pc in retained:
        assert ("rax=rsi*9;", [0]) in rows[pc], rows[pc]

    mask = (1 << 64)-1
    inputs = [0, 1, 2, (1 << 32)-1, 1 << 32, (1 << 32)+1, mask >> 1, 1 << 63, mask-1, mask]
    count = 0
    for pc in (indexed, swapped, joined):
        line = next(t for t, _ in rows[pc] if t.startswith("r15="))
        mult, offset = map(int, re.fullmatch(r"r15=\(rsi\*(\d+)\)\+(\d+);", line).groups())
        for x in inputs:
            inner = (x+(x << 3)) & mask
            expected = inner+4*x if pc == swapped else x+4*inner
            assert (x*mult+offset) & mask == (expected+13) & mask
            count += 1
    for pc in (shift, shifted):
        line = next(t for t, _ in rows[pc] if t.startswith("rdx="))
        mult, bits = map(int, re.fullmatch(r"rdx=u64\(\(rdx\+rax\)\*(\d+)\)<<(\d+);", line).groups())
        for x, y in itertools.product(inputs, repeat=2):
            total = (x+y) & mask
            address = (total+(total << 1)) & mask
            assert ((x+y)*mult << bits) & mask == address*16 & mask
            count += 1
    print(count, "address and shift cases verified,", len(entries), "fixtures")


def verify_exception_entries(exe, root):
    from test_native_seh import invoice, INNER, OUTER

    for n, (middle, scope, safe) in enumerate((
        ("45 89 d8 90 90", INNER, True),  # independent transfer
        ("e8 8e 00 00 00", INNER, False),  # protected call
        ("48 8b 50 18 90", INNER, False),  # faulting load
        ("45 89 d8 90 90", (0x100d, 0x1012, 0x1080, 0x1012), False),  # handler enters use
    )):
        data = invoice([scope, OUTER])
        data[0x20a:0x216] = bytes.fromhex("48 89 c3 "+middle+" 48 f7 db 90")
        path = root/f"handler{n}.dll"
        path.write_bytes(data)
        full = "explain detail=full 0x1000 60\n"
        short = "explain 0x1000 60\n"

        def run(requests):
            raw = subprocess.check_output([exe, path, "--session", "--json", "--source-map=full"],
                                          input=requests.encode())
            return [json.loads(s) for s in raw.splitlines()]

        a, b, c = run(full+short+full)
        d, e, f = run(short+full+short)
        assert a == c == e and b == d == f
        assert a["coverage"]["unresolved"] and "EH filter" in a["scope"], a
        rows = [(t, s) for line in a["lines"]
                for t, s in zip(line["text"].splitlines(), line["src"], strict=True)]
        use = next(i for i, (_, s) in enumerate(rows) if "0x1012" in s)
        if safe:
            assert rows[use] == ("rbx=-rax;", ["0x100a", "0x1012"]), rows
        else:
            assert rows[use] == ("rbx=-rbx;", ["0x1012"]), rows
            assert any("0x100a" in s for _, s in rows[:use]), rows
        page, = run(f"explain detail=full 0x1000 1 {use}\n")
        assert page["coverage"]["unresolved"] and page["lines"][0]["src"] == [rows[use][1]], page
        assert page["lines"][0]["text"] == rows[use][0], page
    print("SEH, query order and single-row source maps verified")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        verify(Path(sys.argv[1]).resolve(), Path(folder))
        verify_memory(Path(sys.argv[1]).resolve(), Path(folder))
        verify_expressions(Path(sys.argv[1]).resolve(), Path(folder))
        verify_predicates(Path(sys.argv[1]).resolve(), Path(folder))
        verify_known_bits(Path(sys.argv[1]).resolve(), Path(folder))
        verify_interleaved(Path(sys.argv[1]).resolve(), Path(folder))
        verify_guarded(Path(sys.argv[1]).resolve(), Path(folder))
        verify_address_uses(Path(sys.argv[1]).resolve(), Path(folder))
        verify_exception_entries(Path(sys.argv[1]).resolve(), Path(folder))
