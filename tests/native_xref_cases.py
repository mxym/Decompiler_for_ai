"""Known PE64 xref inputs. Only the query tool runs, never the fixture."""
import json
import os
from pathlib import Path
import struct
import subprocess


def check_transfer_flags(exe, tmp, program):
    """All sixteen CMOV conditions against concrete integer flags."""
    path = Path(tmp) / "flag-dispatch.exe"
    bodies = [b"\xc3", b"\xc3"]
    ip = 0x1020
    expected = [set(), set()]
    for lhs, rhs, operation in ((0,0,"sub"), (0,1,"sub"), (0x80000000,1,"sub"),
                                (0x7fffffff,0xffffffff,"sub"), (0xffffffff,1,"add"),
                                (0x7fffffff,1,"add"), (0x85,0x81,"test")):
        mask = (1 << 32)-1
        sign = lambda value: (value & mask) - ((1 << 32) if value & (1 << 31) else 0)
        raw = lhs-rhs if operation=="sub" else lhs+rhs if operation=="add" else lhs&rhs
        val = raw & mask
        carry = raw<0 or raw>mask
        math_result = sign(lhs)-sign(rhs) if operation=="sub" else sign(lhs)+sign(rhs)
        overflow = operation!="test" and not (-(1<<31) <= math_result < (1<<31))
        zero, negative, parity = val==0, sign(val)<0, (val & 255).bit_count()%2==0
        conditions=[overflow,carry,zero,carry or zero,negative,parity,negative!=overflow,zero or (negative!=overflow)]
        for cc in range(16):
            body = bytes.fromhex("48 8d 05")+struct.pack("<i",0x1000-ip-7)
            body += bytes.fromhex("48 8d 15")+struct.pack("<i",0x1010-ip-14)
            body += b"\xb9"+struct.pack("<I",lhs)+bytes.fromhex("41 b8")+struct.pack("<I",rhs)
            body += bytes.fromhex({"sub":"44 39 c1","add":"44 01 c1","test":"44 85 c1"}[operation])
            body += bytes((0x48,0x0f,0x40+cc,0xc2))
            expected[int(bool(conditions[cc//2]) != bool(cc&1))].add(ip+len(body))
            body += bytes.fromhex("ff d0 c3")
            bodies.append(body)
            ip += (len(body)+15) & ~15
    # With incoming flags unconstrained, a Jcc may imply a different
    # condition or its complement. Check every guard/CMOV pairing.
    def takes(cc, flags):
        cf,pf,zf,sf,of=(bool(flags & (1<<i)) for i in range(5))
        return (of,cf,zf,cf or zf,sf,pf,sf!=of,zf or (sf!=of))[cc//2] != bool(cc&1)
    for guard_first in (True, False):
        for guard in range(16):
            for select in range(16):
                body = bytes.fromhex("48 8d 05") + struct.pack("<i", 0x1000-ip-7)
                body += bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1010-ip-14)
                cmov = bytes((0x48, 0x0f, 0x40+select, 0xc2))
                branch = bytes((0x70+guard, 6 if guard_first else 2))
                body += branch+cmov if guard_first else cmov+branch
                for choice in {takes(select,k) for k in range(32) if not takes(guard,k)}:
                    expected[int(choice)].add(ip+len(body))
                body += bytes.fromhex("ff d0 c3")
                bodies.append(body)
                ip += (len(body)+15) & ~15
    blob,_=program(bodies)
    path.write_bytes(blob)
    for _ in range(2):
        rows=subprocess.check_output([exe,path, "--json=v1","--xref=-","--native-limit=4096"],input=b"1000\n1010\n",
                                     env=dict(os.environ,DFA_CACHE=str(Path(tmp)/"flag-cache")),timeout=30)
        for row,truth in zip(map(json.loads,rows.splitlines()),expected,strict=True):
            found={v["rva"] for v in row["lines"] if v["text"]=="indirect-call"}
            assert truth==found and row["coverage"]=="reachable_only",(truth-found,found-truth,row["scope"])

    # An internal computed jump must bring the selected block into each
    # function view. A CALL through the very same pointer remains a call.
    for wide in (False,True):
        padding=b"\x90"*(4097 if wide else 0)
        for jump in (False,True):
            first=0x1000+len(padding)
            body=padding+bytes.fromhex("48 8d 05")+struct.pack("<i",9)
            body+=bytes.fromhex("ff e0" if jump else "ff d0")+b"\xc3"+b"\xcc"*6
            dest=first+16
            body+=bytes.fromhex("b8 2a 00 00 00 c3")
            blob,_=program([body])
            path=Path(tmp)/f"local-target-{wide}-{jump}.exe"
            path.write_bytes(blob)
            queries=["asm func:entry 32 "+str(len(padding)), "explain entry 32", "explain detail=full entry 32",
                     "asm func:entry,entry 32 "+str(len(padding)), f"xref {dest:x} 16"]
            # A large function uses independent 4096-op windows. Its leading
            # NOP run is compressed by the body renderer.
            rows=subprocess.check_output([exe,path, "--json=v1","--session","--gpu=off"],
                 input=("\n".join(queries)+"\n").encode(),env=dict(os.environ,DFA_CACHE=str(Path(tmp)/"local-cache")))
            asm,explain,decompile,batch,refs=map(json.loads,rows.splitlines())
            copies = [item["answer"] for item in batch["functions"]]
            for page in (asm, explain, decompile, *copies):
                assert any(f"-> +0x{dest:x}" in line["text"] for line in page["lines"]), (wide, jump, page)
                assert "unresolved indirect jump" not in page.get("scope",""), page
            for page in (asm, *copies):
                assert (dest in [line["rva"] for line in page["lines"]])==jump, page
            assert {"rva":first+7,"text":"indirect-jump" if jump else "indirect-call"} in refs["lines"], refs


def check_transfer_batches(exe, tmp, program):
    # Each helper selects the same two targets in different orders. The
    # indirect call must see both the branch and fall-through predecessor.
    count = 8451
    bodies = [b"\xc3", b"\xc3"]
    for i in range(count):
        pc = 0x1020 + 32*i
        a, b = (0x1000, 0x1010) if i % 3 else (0x1010, 0x1000)
        body = b"\x48\x8d\x05" + struct.pack("<i", a-pc-7)
        body += bytes.fromhex("85 c9 74 07 48 8d 05") + struct.pack("<i", b-pc-18)
        bodies.append(body + bytes.fromhex("ff d0 c3"))
    path = Path(tmp) / "batch.exe"
    path.write_bytes(program(bodies)[0])
    pages = [(target, skip) for target in (0x1000, 0x1010)
             for skip in (0, 29, 253, 4093, 16381, 2*count-3, 2*count)]
    commands = "".join(f"xref {target:x} 8 {skip}\n" for target, skip in pages).encode()
    expected = None
    for cache in ("batch-a", "batch-b", "batch-a"):
        raw = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"], input=commands,
            env=dict(os.environ, DFA_CACHE=str(Path(tmp) / cache)), timeout=30)
        if expected is not None:
            assert raw == expected
            continue
        expected = raw
        for answer, (target, skip) in zip(map(json.loads, raw.splitlines()), pages, strict=True):
            rows = []
            for pos in range(skip, min(skip+8, 2*count)):
                i = pos // 2
                first = (target == 0x1000) == bool(i % 3)
                offset = 18 if pos % 2 else 0 if first else 11
                rows.append((0x1020 + 32*i + offset, "indirect-call" if pos % 2 else "address"))
            assert [(v["rva"], v["text"]) for v in answer["lines"]] == rows, answer
            assert answer["limited"] == (skip+8 < 2*count), answer


def check_xref_identity(exe, root, image):
    # Move .text into the middle of the file. Replacing one byte in a
    # relative call leaves both ends, the length and the write time intact.
    path = root / "same-size.exe"
    offset = 0x20000
    data = image()
    data.extend(bytes(2 * offset - len(data)))
    data[offset:offset+512] = data[0x200:0x400]
    struct.pack_into("<I", data, 0x98+240+20, offset)
    path.write_bytes(data)
    stamp = path.stat().st_mtime_ns
    cache = root / "same-size-cache"
    env = dict(os.environ, DFA_CACHE=str(cache))

    def rows(request):
        answers = subprocess.check_output([exe,path, "--json=v1","--session","--gpu=off"],
                                          input=request,env=env,timeout=30)
        return [json.loads(line)["lines"] for line in answers.splitlines()]

    assert rows(b"asm entry 1\n")[0] and not list(cache.rglob("*.qix"))
    request = b"xref 1020 1\nxref 1040 1\n"
    first,second = rows(request)
    assert first and not second, (first,second)
    index, = cache.rglob("*.qix")
    published = index.stat().st_mtime_ns
    assert rows(request)==[first,second] and index.stat().st_mtime_ns==published
    with path.open("r+b") as fp:
        fp.seek(offset+1)
        fp.write(b"\x3b")
    os.utime(path,ns=(stamp,stamp))
    assert rows(request)==[second,first]
    assert len(list(cache.rglob("*.qix")))==2


def check_xref_cases(exe, tmp, image):
    root = Path(tmp) / "xref-cases"
    root.mkdir()
    check_xref_identity(exe, root, image)
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))
    base = 0x140000000

    def fresh():
        data = image()
        data[0x200:0x400] = b"\xcc" * 512
        data[0x400:] = bytes(512)
        struct.pack_into("<I", data, 0x98 + 240 + 40 + 8, 512)
        return data

    def directories(data, i, rva, size):
        struct.pack_into("<II", data, 0x98 + 112 + 8 * i, rva, size)

    def code(data, rva, op):
        start = 0x200 + rva - 0x1000
        data[start:start + len(op)] = op

    def relative(op, ip, target):
        return op + struct.pack("<i", target - ip - len(op) - 4)

    def query(data, name, *locations):
        path = root / (name + ".exe")
        path.write_bytes(data)
        args = [exe, path, "--json=v1", "--xref=-"]
        inputs = ("\n".join(locations) + "\n").encode()
        def rows():
            out = subprocess.check_output(args, input=inputs, env=env, timeout=20)
            return list(map(json.loads, out.splitlines()))
        cold = rows()
        assert len(cold) == len(locations) and rows() == cold, (name, cold)
        return cold

    def line(ip, kind):
        return {"rva": ip, "text": kind}

    # A contiguous CHAININFO row can start on data. The first slot
    # spells JS 1092, landing inside the following function's JA. Walking
    # it would invent a branch and lose the second switch and its CALL.
    data = fresh()
    directories(data, 3, 0x2040, 36)
    primary = (0x1000, 0x1080, 0x2080)
    struct.pack_into("<9I", data, 0x440, *primary, 0x1080, 0x108c, 0x2090, 0x108c, 0x10f0, 0x2080)
    data[0x480] = 1
    struct.pack_into("<4I", data, 0x490, 0x21, *primary)
    for entry, table in ((0x1000, 0x1080), (0x108c, 0x2000)):
        block = bytes.fromhex("8b c1 83 f8 02 77 50")
        block += relative(b"\x48\x8d\x15", entry + len(block), 0)
        block += bytes.fromhex("8b 84 82") + struct.pack("<I", table)
        block += bytes.fromhex("48 03 c2 ff e0")
        code(data, entry, block)
        code(data, entry + 0x57, b"\xc3")
    code(data, 0x1080, struct.pack("<3I", 0x1078, 0x1070, 0x1060))
    struct.pack_into("<3I", data, 0x400, 0x10c0, 0x10d0, 0x10e0)
    for target in (0x1060, 0x1070, 0x1078, 0x10c0, 0x10e0, 0x10f0):
        code(data, target, b"\xc3")
    code(data, 0x10d0, relative(b"\xe8", 0x10d0, 0x10f0) + b"\xc3")
    answers = query(data, "embedded-chain", "1092", "1078", "10d0", "10f0")
    assert [a["lines"] for a in answers] == [[], [line(0x1018, "indirect-jump")],
            [line(0x10a4, "indirect-jump")], [line(0x10d0, "call")]], answers

    # Keep actual branch/metadata roots, discontiguous fragments and
    # unverified chains. An ordinary adjacent row remains independent.
    code(data, 0x1000, b"\xc3")
    code(data, 0x1080, relative(b"\xe8", 0x1080, 0x10f0) + b"\xc3")
    for mode in ("branch", "detached", "damaged", "independent", "entry"):
        changed = data.copy()
        if mode == "branch":
            code(changed, 0x1000, b"\xeb\x7e")
        elif mode == "detached":
            for offset in (0x444, 0x498):
                struct.pack_into("<I", changed, offset, 0x107f)
        elif mode == "damaged":
            struct.pack_into("<I", changed, 0x49c, 0x2084)
        elif mode == "independent":
            changed[0x490] = 1
        else:
            struct.pack_into("<I", changed, 0x98 + 16, 0x1080)
        calls, = query(changed, "chain-" + mode, "10f0")
        assert calls["lines"] == [line(0x1080, "call"), line(0x10d0, "call")], (mode, calls)

    # One run is invalid as UTF-8 but valid as UTF-16LE. Another contains
    # an unpaired surrogate only at the even alignment. Exact references
    # and a separate string after the terminator must survive both misses.
    data = fresh()
    data[0x400:0x40a] = b"ABCD\xffEFG\0\0"
    data[0x410:0x41a] = b"A\0B\0\0\xd8Y\0\0\0"
    data[0x420:0x426] = b"label\0"
    for i, target in enumerate((0x2000, 0x2006, 0x2010, 0x2020)):
        ip = 0x1000 + i * 7
        code(data, ip, relative(b"\x48\x8d\x15", ip, target))
    code(data, 0x101c, b"\xc3")
    locations = ("str:402", "str:406", "wstr:402", "wstr:412", "wstr:416", "wstr:415", "str:422")
    rows = query(data, "mixed-string-runs", *locations, *reversed(locations))
    assert rows == rows[::-1]
    assert [[v["rva"] for v in r["lines"]] for r in rows[:7]] == [[], [0x1007], [0x1000], [], [], [], [0x1015]]
    for i in range(7):
        assert ("exact hit only" in rows[i]["scope"]) == (i in (0, 1, 3, 4)), rows[i]

    # A relocation page can start before the read-only section. The first
    # query crosses a gap in the slots, but an indexed load on either page
    # of address references must remain available for the adjacent slot.
    for reader in (None, 0, 64):
        data = fresh()
        struct.pack_into("<I", data, 0x98 + 32, 0x200)
        struct.pack_into("<I", data, 0x98 + 240 + 8, 512)
        struct.pack_into("<I", data, 0x98 + 240 + 40 + 12, 0x2200)
        data[0x410:0x416] = b"label\0"
        for offset in (0x40, 0x48, 0x60):
            struct.pack_into("<Q", data, 0x400 + offset, base + 0x2210)
        directories(data, 5, 0x22c0, 16)
        struct.pack_into("<II4H", data, 0x4c0, 0x2000, 16, 0xa240, 0xa248, 0xa260, 0)
        body = bytearray()
        for i in range(65):
            body += relative(b"\x48\x8d\x15", 0x1000 + len(body), 0x2240)
            if i == reader:
                body += b"\x48\x8b\x04\xca"
        code(data, 0x1000, body + b"\xc3")
        gap, near, again = query(data, f"paged-base-{reader}", "2260", "2248", "2260")
        assert not gap["lines"] and again == gap
        expected = [] if reader is None else [line(0x1007 + reader * 7, "table +0x2240 reads slot +0x2248 if index=1")]
        assert near["lines"] == expected, near

    # A long fall-through revisits its pending destinations and seals a
    # predecessor run. The first branch in that run still supplies a distinct
    # target for CALL RAX. Neither target is reachable by fall-through.
    data=fresh()[:512]
    span=(2<<20)+4096
    a,b=0x1000+span-2,0x1000+span-1
    struct.pack_into("<H",data,0x86,1)
    struct.pack_into("<I",data,0x98+56,0x1000+span)
    struct.pack_into("<III",data,0x98+240+8,span,0x1000,span)
    data+=relative(bytes.fromhex("48 8d 05"),0x1000,a)+bytes.fromhex("85 c9 74 07")
    data+=relative(bytes.fromhex("48 8d 05"),0x100b,b)+bytes.fromhex("ff d0")
    data+=b"\x75\x00"*(1<<20)+b"\xc3"
    data+=bytes(512+span-len(data)-2)+b"\xc3\xc3"
    first,second,join=query(data,"sealed-predecessor-run",f"{a:x}",f"{b:x}","1012")
    assert line(0x1012,"indirect-call") in first["lines"] and line(0x1012,"indirect-call") in second["lines"]
    assert [row["rva"] for row in join["lines"]]==[0x1009] and "unresolved calls" not in join["scope"],join

    # A leaf reached solely through a register calls a second leaf. Neither
    # has a .pdata row. Later mutations must not invent an edge to that leaf.
    for name, prefix, tail, kind, known in [
        ("lea", b"\x48\x8d\x05", bytes.fromhex("ff d0"), "indirect-call", True),
        ("copy", b"\x4c\x8d\x15", bytes.fromhex("4d 89 d3 90 49 ff e3"), "indirect-jump", True),
        ("load", b"\x48\x8b\x05", bytes.fromhex("ff d0"), "indirect-call", True),
        ("prepare-arg", b"\x48\x8d\x05", bytes.fromhex("31 d2 ff d0"), "indirect-call", True),
        ("immediate-arg", b"\x48\x8d\x05", bytes.fromhex("41 b8 05 00 00 00 ff d0"), "indirect-call", True),
        ("cmp-test", b"\x48\x8d\x05", bytes.fromhex("39 d0 85 c0 ff d0"), "indirect-call", True),
        ("xor-pointer", b"\x48\x8d\x05", bytes.fromhex("31 c0 ff d0"), "indirect-call", False),
        ("narrow-copy", b"\x48\x8d\x05", bytes.fromhex("89 c0 ff d0"), "indirect-call", False),
        ("wrong-reg", b"\x48\x8d\x05", bytes.fromhex("ff d1"), "indirect-call", False),
        ("partial-write", b"\x48\x8d\x05", bytes.fromhex("b0 01 ff d0"), "indirect-call", False),
        ("call-clobber", b"\x48\x8d\x05", bytes.fromhex("e8 64 00 00 00 ff d0"), "indirect-call", False),
        ("seven-nops", b"\x48\x8d\x05", b"\x90" * 7 + bytes.fromhex("ff d0"), "indirect-call", True),
    ]:
        data = fresh()
        pointed = 0x2020 if name == "load" else 0x1030
        struct.pack_into("<Q", data, 0x420, base + 0x1030)
        code(data, 0x1000, relative(prefix, 0x1000, pointed) + tail + b"\xc3")
        code(data, 0x1030, relative(b"\xe8", 0x1030, 0x1020) + b"\xc3")
        code(data, 0x1020, b"\xc3")
        calls, leaf = query(data, name, "1020", "1030")
        assert calls["lines"] == ([line(0x1030, "call")] if known else []), (name, calls)
        transfers = [x for x in leaf["lines"] if x["text"].startswith("indirect-")]
        size = 3 if name == "copy" else 2
        assert transfers == ([line(0x1007 + len(tail) - size, kind)] if known else []), (name, leaf)
        assert calls["coverage"] == "partial" and calls["limited"] is False
        if not known:
            assert "unresolved calls=1" in calls["scope"], (name, calls)

    for name, writable, iat, delay, valid in [
        ("readonly", False, False, False, True), ("writable", True, False, False, False),
        ("iat", False, True, False, False), ("delay", False, False, True, False),
        ("external", False, False, False, False), ("data-target", False, False, False, False),
    ]:
        data = fresh()
        if writable:
            struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
        if iat:
            directories(data, 12, 0x2020, 8)
        if delay:
            directories(data, 13, 0x2040, 64)
            struct.pack_into("<8I", data, 0x440, 1, 0x20d0, 0, 0x2020, 0x20a0, 0, 0, 0)
            struct.pack_into("<Q", data, 0x4a0, 0x20b0)
        pointer = 0x7fff12345678 if name == "external" else base + (0x2100 if name == "data-target" else 0x1030)
        struct.pack_into("<Q", data, 0x420, pointer)
        code(data, 0x1000, relative(b"\xff\x25", 0x1000, 0x2020))
        code(data, 0x1030, relative(b"\x48\x8d\x05", 0x1030, 0x2000) + b"\xc3")
        slot, dest, nested = query(data, name, "2020", "1030", "2000")
        assert slot["lines"] == [line(0x1000, "memory")]
        assert dest["lines"] == ([line(0x1000, "indirect-jump")] if valid else []), (name, dest)
        assert nested["lines"] == ([line(0x1030, "address")] if valid else []), (name, nested)
        if not valid:
            assert "unresolved jumps=1" in dest["scope"]

    # Alignment padding with a syntactic RIP operand never accesses its target.
    for name, prefix in (("fast", b""), ("prefixed", b"\x66")):
        data = fresh()
        code(data, 0x1000, relative(prefix + bytes.fromhex("0f 1f 05"), 0x1000, 0x2020) + b"\xc3")
        row, = query(data, "padding-" + name, "2020")
        assert row["lines"] == [], row

    # A VA literal is useful only when consumed as a full-width code pointer.
    data = fresh()
    code(data, 0x1000, bytes.fromhex("49 ba") + struct.pack("<Q", base + 0x1030) +
         bytes.fromhex("4d 8b da 41 ff d3 c3"))
    code(data, 0x1030, b"\xc3")
    row, = query(data, "literal", "1030")
    assert row["lines"] == [line(0x100d, "indirect-call")], row
    # The same bytes inside an immediate never become an instruction start.
    code(data, 0x1000, bytes.fromhex("48 b8 90 48 8d 05 23 00 00 00 ff d0 c3"))
    row, = query(data, "interior", "1030")
    assert row["lines"] == [] and "unresolved calls=1" in row["scope"]

    # Scan the transfer before its fall-through producer. Exercise a 64-bit
    # bitmap-word boundary, a register copy at the join and both seed orders.
    for first in (0x103e, 0x1037):
        data = fresh()
        struct.pack_into("<I", data, 0x98 + 16, first)
        directories(data, 3, 0x2000, 24)
        struct.pack_into("<6I", data, 0x400, 0x1037, 0x1044, 0, 0x103e, 0x1044, 0)
        code(data, 0x1037, relative(b"\x48\x8d\x05", 0x1037, 0x1080) + bytes.fromhex("49 89 c3 41 ff d3 c3"))
        code(data, 0x1080, b"\xc3")
        row, = query(data, f"join-{first}", "1080")
        assert row["lines"] == [line(0x1037, "address"), line(0x1041, "indirect-call")], row
        assert row["coverage"] == "partial" and "unresolved calls=1" in row["scope"], row

    # The unresolved call in the first walk can be more than 18 bytes past
    # the join. The later .pdata walk provides a real pointer on this path.
    data = fresh()
    struct.pack_into("<I", data, 0x98 + 16, 0x103c)
    directories(data, 3, 0x2000, 12)
    struct.pack_into("<3I", data, 0x400, 0x1035, 0x1063, 0)
    setup = bytes.fromhex("41 b8 01 00 00 00") * 6
    code(data, 0x1035, relative(b"\x48\x8d\x05", 0x1035, 0x1080) + setup + bytes.fromhex("ff d0 c3"))
    code(data, 0x1080, b"\xc3")
    row, = query(data, "long-join", "1080")
    assert row["lines"] == [line(0x1035, "address"), line(0x1060, "indirect-call")], row

    # Indirect dispatch through a register or stack slot, with two reaching
    # definitions. Keep every proven target and flag an unknown incoming arm.
    for stack in (False, True):
        for unknown in (False, True):
            data = fresh()
            body = bytearray()
            def append(raw):
                body.extend(bytes.fromhex(raw))
            def lea(target):
                body.extend(relative(b"\x48\x8d\x05", 0x1000 + len(body), target))
            append("85 c9 74 00")
            lea(0x1080)
            if stack: append("48 89 44 24 20")
            append("eb 00")
            skip = len(body) - 1
            body[3] = len(body) - 4
            if unknown: append("48 89 d0")
            else: lea(0x10a0)
            if stack: append("48 89 44 24 20")
            body[skip] = len(body) - skip - 1
            site = 0x1000 + len(body)
            append("ff 54 24 20 c3" if stack else "ff d0 c3")
            code(data, 0x1000, body)
            for target in (0x1080, 0x10a0): code(data, target, b"\xc3")
            a, b = query(data, f"dispatch-{stack}-{unknown}", "1080", "10a0")
            edge = line(site, "indirect-call")
            assert edge in a["lines"] and (edge in b["lines"]) != unknown, (a, b)
            assert ("unresolved calls=1" in a["scope"]) == unknown, a

    # Shared flags can exclude one CMOV arm. An intervening TEST makes
    # the two decisions independent. Two complementary CMOVs overwrite RAX.
    for label, ops, expected in (
        ("fallthrough-nz", "74 06 48 0f 44 c2", [True, False]),
        ("fallthrough-z", "75 06 48 0f 44 c2", [False, True]),
        ("new-flags", "74 09 45 85 c0 48 0f 44 c2", [True, True]),
        ("opposites", "48 0f 44 c2 48 0f 45 c2", [False, True]),
        # CMP supplies independent incoming values. INC preserves CF, while
        # the later TEST R8D/R8D overwrites all flags consumed by CMOVB.
        ("inc-before-choice", "83 f9 05 76 09 41 ff c0 48 0f 42 c2", [True, False]),
        ("inc-after-choice", "83 f9 05 48 0f 42 c2 41 ff c0 76 02", [True, False]),
        ("test-after-choice", "83 f9 05 48 0f 42 c2 45 85 c0 76 02", [True, True]),
    ):
        data = fresh()
        prefix = relative(b"\x48\x8d\x05", 0x1000, 0x1080) + relative(b"\x48\x8d\x15", 0x1007, 0x10a0)
        prefix += bytes.fromhex("85 c9 " + ops)
        code(data, 0x1000, prefix + bytes.fromhex("ff d0 c3"))
        for target in (0x1080, 0x10a0): code(data, target, b"\xc3")
        answers = query(data, label, "1080", "10a0")
        assert [line(0x1000 + len(prefix), "indirect-call") in a["lines"] for a in answers] == expected, answers

    # A callee may preserve the selected pointer or overwrite it even when
    # the register would normally be callee-saved. Inspect the actual body.
    for preserved in (True, False):
        data = fresh()
        code(data, 0x1000, relative(bytes.fromhex("4c 8d 25"), 0x1000, 0x1080) +
             relative(b"\xe8", 0x1007, 0x10a0) + bytes.fromhex("41 ff d4 c3"))
        code(data, 0x1080, b"\xc3")
        code(data, 0x10a0, bytes.fromhex("31 c0 c3" if preserved else "45 31 e4 c3"))
        row, = query(data, f"callee-preserve-{preserved}", "1080")
        assert (line(0x100c, "indirect-call") in row["lines"]) == preserved, row

    # The zero arm defines RDX but a subsequent CMOVNZ can use only the
    # nonzero arm's definition until another instruction replaces the flags.
    for independent in (True, False):
        data = fresh()
        body = relative(bytes.fromhex("48 8d 05"), 0x1000, 0x1080) + bytes.fromhex("85 c9 74 09")
        body += relative(bytes.fromhex("48 8d 15"), 0x100b, 0x10c0) + bytes.fromhex("eb 07")
        body += relative(bytes.fromhex("48 8d 15"), 0x1014, 0x10a0)
        if independent: body += bytes.fromhex("45 85 c0")
        body += bytes.fromhex("48 0f 45 c2")
        code(data, 0x1000, body + bytes.fromhex("ff d0 c3"))
        for target in (0x1080, 0x10a0, 0x10c0): code(data, target, b"\xc3")
        answers = query(data, f"joined-flags-{independent}", "1080", "10a0", "10c0")
        edge = line(0x1000 + len(body), "indirect-call")
        assert [edge in a["lines"] for a in answers] == [True, independent, True], answers

    # GCC loads the selected callback before its tail jump. MSVC can jump
    # directly through a slot on the taken edge of the unsigned check.
    for variant in ("gcc","msvc","call","wide-index","signed","wrong-compare","writable","bad-slot","extra-entry"):
        data = fresh()
        struct.pack_into("<QQ",data,0x420,base+0x1080,0 if variant=="bad-slot" else base+0x10a0)
        if variant=="writable":
            struct.pack_into("<I",data,0x98+240+40+36,0xc0000040)
        if variant in ("msvc","call"):
            body = bytes.fromhex("83 f9 02 72 01 c3 89 c8")
            body += relative(bytes.fromhex("4c 8d 05"),0x1008,0x2020) + bytes.fromhex("89 d1")
            site = 0x1000+len(body)
            body += bytes.fromhex("41 ff 14 c0 c3" if variant=="call" else "41 ff 24 c0")
        else:
            body = bytes.fromhex("83 fa 01" if variant=="wrong-compare" else "83 f9 01")
            body += bytes.fromhex("7f 11" if variant=="signed" else "77 11")
            body += bytes.fromhex("90 90" if variant=="wide-index" else "89 c9")
            body += relative(bytes.fromhex("48 8d 05"),0x1007,0x2020) + bytes.fromhex("48 8b 04 c8 89 d1")
            site = 0x1000+len(body)
            body += bytes.fromhex("ff e0 c3")
        code(data,0x1000,body)
        if variant=="extra-entry":
            directories(data,3,0x2060,12)
            struct.pack_into("<III",data,0x460,0x1005,0x1016,0)
        for target in (0x1080,0x10a0): code(data,target,b"\xc3")
        a,b = query(data,"pointer-table-"+variant,"1080","10a0")
        valid = variant in ("gcc","msvc","call","bad-slot","extra-entry")
        edge = line(site,"indirect-call" if variant=="call" else "indirect-jump")
        assert (edge in a["lines"])==valid and (edge in b["lines"])==(valid and variant!="bad-slot"), (variant,a,b)
        assert ("unresolved" in a["scope"])==(variant not in ("gcc","msvc","call")), (variant,a)
        if variant in ("gcc", "msvc", "call", "bad-slot", "writable"):
            path = root / f"pointer-table-{variant}.exe"
            commands = b"explain entry 32\nexplain detail=full entry 32\nasm func:entry 32\n"
            raw = subprocess.check_output([exe, path, "--json=v1", "--session"], env=env, input=commands)
            for page in map(json.loads, raw.splitlines()):
                text = "\n".join(item["text"] for item in page["lines"])
                if variant == "writable":
                    assert " -> " not in text, page
                else:
                    suffix = "?" if variant == "bad-slot" else "+0x10a0"
                    assert f" -> +0x1080, {suffix}" in text, (variant, page)

    # Records can carry a pointer at a nonzero field offset. The pointer
    # beside it is a decoy, not another entry of a dense callback array.
    for variant in ("shift","reverse","imul","scaled","copy","signed","wide","changed","unknown","writable"):
        data=fresh()
        stride=24 if variant in ("imul","scaled") else 16
        for i,target in enumerate((0x1080,0x10a0,0x1080)):
            struct.pack_into("<QQ",data,0x420+i*stride,base+0x10c0,base+target)
        if variant=="writable":
            struct.pack_into("<I",data,0x98+240+40+36,0xc0000040)
        body=bytearray.fromhex("83 fa 02 77 00 89 d2")
        if variant=="signed": body[3]=0x7f
        if variant=="wide": body[5:7]=b"\x90\x90"
        body+=relative(bytes.fromhex("48 8d 35"),0x1007,0x2020)
        body+=bytes.fromhex("0f b7 41 0c")
        if variant=="changed": body+=bytes.fromhex("89 ca")
        if variant=="unknown": body+=bytes.fromhex("48 d3 e2")
        elif variant=="imul": body+=bytes.fromhex("48 6b d2 18")
        elif variant=="scaled": body+=bytes.fromhex("48 8d 14 52")
        else: body+=bytes.fromhex("48 c1 e2 04")
        if variant=="scaled":
            body+=bytes.fromhex("48 8d 74 d6 08")
        elif variant=="reverse":
            body+=bytes.fromhex("48 01 f2 48 89 d6")
        else:
            body+=bytes.fromhex("48 01 d6")
        body+=bytes.fromhex("3b 46 10 72 00")
        guard=len(body)-1
        if variant=="copy": body+=bytes.fromhex("48 8b 46 08")
        site=0x1000+len(body)
        body+=bytes.fromhex("ff d0" if variant=="copy" else "ff 16" if variant=="scaled" else "ff 56 08")
        body[4],body[guard]=len(body)-5,len(body)-guard-1
        code(data,0x1000,body+b"\xc3")
        for target in (0x1080,0x10a0,0x10c0): code(data,target,b"\xc3")
        answers=query(data,"record-table-"+variant,"1080","10a0","10c0")
        valid=variant in ("shift","reverse","imul","scaled","copy")
        edge=line(site,"indirect-call")
        assert [edge in a["lines"] for a in answers]==[valid,valid,False],(variant,answers)
        assert ("unresolved calls" not in answers[0]["scope"])==valid,(variant,answers)
        path=root/f"record-table-{variant}.exe"
        raw=subprocess.check_output([exe,path, "--json=v1","--session"],env=env,input=b"calls entry\nexplain entry 48\n")
        for page in map(json.loads,raw.splitlines()):
            assert (" -> +0x1080, +0x10a0" in str(page))==valid,(variant,page)

    # TEST, a lower bound or a hole can exclude callbacks inside a valid
    # table. Reversing the order of the guards must not change their effect.
    for kind,check,allowed in (("nonzero","85 c9 74 00",{1,2,3}),
                               ("middle","83 f9 01 76 00",{2,3}),
                               ("odd","f6 c1 01 74 00",{1,3}),
                               ("hole","83 f9 02 74 00",{0,1,3}),
                               ("loose","81 f9 ff 00 00 00 77 00",{0,1,2,3}),
                               ("low","f6 c1 02 75 00",{0,1}),
                               ("doubled","83 f9 03 74 00",{0,2}),
                               ("twice-plus-one","83 f9 00 74 00",{1,3}),
                               ("blocked","83 f9 01 74 00",set()),
                               ("masked","83 f9 03 74 00",{0,1}),
                               ("force-bit","83 f9 00 74 00",{2,3})):
        for reverse in (False,True):
            data=fresh()
            targets=[0x1080+i*16 for i in range(4)]
            for i,target in enumerate(targets):
                struct.pack_into("<Q",data,0x420+16*i,base+target)
                code(data,target,b"\xc3")
            checks=[bytes.fromhex(s) for s in ("83 f9 03 77 00",check)]
            if reverse:
                checks.reverse()
                # A read of an unrelated field between two guards.
                checks.insert(1,bytes.fromhex("8b 32"))
            producer=bytes.fromhex({"doubled":"01 c9","twice-plus-one":"8d 4c 09 01",
                                    "blocked":"b9 01 00 00 00","masked":"83 e1 01",
                                    "force-bit":"83 c9 02"}.get(kind,""))
            body=bytearray(producer+b"".join(checks))+bytes.fromhex("89 c9")
            body+=relative(bytes.fromhex("48 8d 1d"),0x1000+len(body),0x2020)
            body+=bytes.fromhex("48 c1 e1 04 48 01 cb")
            site=0x1000+len(body)
            body+=bytes.fromhex("ff 13")
            for j in (len(producer)+len(checks[0]),len(producer)+sum(map(len,checks))):
                body[j-1]=len(body)-j
            code(data,0x1000,body+b"\xc3")
            key=f"index-filter-{kind}-{reverse}"
            answers=query(data,key,*(f"{v:x}" for v in targets))
            edge=line(site,"indirect-call")
            assert {i for i,a in enumerate(answers) if edge in a["lines"]}==allowed,(key,answers)
            raw=subprocess.check_output([exe,root/(key+".exe"), "--json=v1","--session"],env=env,
                                        input=b"calls entry\nasm func:entry 32\nexplain entry 32\n")
            for page in map(json.loads,raw.splitlines()):
                assert {i for i,t in enumerate(targets) if f"+0x{t:x}" in str(page)}==allowed,(key,page)

    # A constant index into a bounded table selects exactly one callback.
    # Index two takes the return path before reaching the tail jump.
    for index in (0, 1, 2):
        data = fresh()
        struct.pack_into("<QQ", data, 0x420, base+0x1080, base+0x10a0)
        body = b"\xb9" + struct.pack("<I", index) + bytes.fromhex("83 f9 02 73 0c 89 c9")
        body += relative(bytes.fromhex("48 8d 05"), 0x100c, 0x2020)
        body += bytes.fromhex("ff 24 c8 c3")
        code(data, 0x1000, body)
        for target in (0x1080, 0x10a0):
            code(data, target, b"\xc3")
        answers = query(data, f"constant-table-{index}", "1080", "10a0")
        edge = line(0x1013, "indirect-jump")
        assert [edge in answer["lines"] for answer in answers] == [index==0, index==1], answers

    # Code fixups distinguish absolute address literals from ordinary numeric
    # constants. A moffs load/store is a memory use even with a DIR64 fixup.
    data = fresh()
    value = struct.pack("<Q", base + 0x2040)
    code(data, 0x1000, b"\x48\xb8"+value+b"\x48\xa1"+value+b"\x48\xa3"+value+b"\x48\xba"+value+b"\xc3")
    directories(data, 5, 0x2080, 16)
    struct.pack_into("<II4H", data, 0x480, 0x1000, 16, 0xa002, 0xa00c, 0xa016, 0)
    absolute, = query(data, "absolute-fields", "2040")
    assert absolute["lines"] == [line(0x1000,"address"), line(0x100a,"memory"), line(0x1014,"memory")], absolute

    # Acknowledging a background query preserves the foreground answer.
    commands = "asm entry 1\nxref 2040 1 &\nxref 2040 &\nasm @1 1\nwait\nnext\nwait\n"
    pages = subprocess.check_output([exe, root / "absolute-fields.exe", "--json=v1", "--session=full"], env=env,
                                    input=commands.encode(), timeout=20).splitlines()
    asm, ack, busy, same, first, second, empty = map(json.loads, pages)
    assert ack == {"pending":"xref"} and "error" in busy and "error" in empty
    assert asm == same and first["lines"][0]["rva"] == 0x1000 and second["lines"][0]["rva"] == 0x100a

    # Fixed-stride blocks reconstructed from disk must distinguish hits from
    # addresses between two targets and fall back for an outlier in the middle.
    data = fresh()
    section = 0x98 + 240
    struct.pack_into("<H", data, 0x86, 1)
    struct.pack_into("<I", data, 0x98 + 56, 0x10000)
    data = data[:0x200]
    count = 530
    struct.pack_into("<III", data, section + 8, count * 7 + 1, 0x1000, count * 7 + 1)
    sources = {}
    for i in range(count):
        ip = 0x1000 + i * 7
        dest = 0x8000 + i * 10 + (i == 381)
        sources[dest] = line(ip, "address")
        data.extend(relative(bytes.fromhex("48 8d 05"), ip, dest))
    data.append(0xc3)
    requests = [0x8000 + i * 10 + offset for i in (0, 10, 255, 256, 381, 511, 512, 529)
                for offset in (0, 1, 5)]
    rows = query(data, "strides", *[f"{r:x}" for r in requests])
    for addr, row in zip(requests, rows):
        assert row["lines"] == ([sources[addr]] if addr in sources else []), (addr, row)
        assert row["limited"] is False

    # Several source strides for one target across independent encoded groups.
    # The last group contains repeated targets and jumps over unmapped hits.
    data = fresh()[:0x200]
    struct.pack_into("<H", data, 0x86, 1)
    struct.pack_into("<I", data, 0x98 + 56, 0x10000)
    expected = {}
    for i in range(775):
        ip = 0x1000 + len(data) - 0x200
        dest = 0x8000 if i < 700 else 0x8002 + 2 * ((i - 700) // 3)
        expected.setdefault(dest, []).append(line(ip, "address"))
        data.extend(relative(bytes.fromhex("48 8d 05"), ip, dest))
        if i % 2: data.append(0x90)
    data.append(0xc3)
    size = len(data) - 0x200
    struct.pack_into("<III", data, section + 8, size, 0x1000, size)
    cache_dir = root / "cache"
    old = set(cache_dir.rglob("*.qix"))
    all_rows = query(data, "nearby", "8000", "8001", "8002", "8032")
    assert all_rows[0]["limited"] and not all_rows[1]["lines"]
    assert all_rows[2]["lines"] == expected[0x8002]
    assert all_rows[3]["lines"] == expected[0x8032]
    index, = set(cache_dir.rglob("*.qix")) - old
    assert index.stat().st_size < 1100, index.stat().st_size
    for skip in (0, 255, 256, 511, 512, 699, 700, 701):
        page = json.loads(subprocess.check_output([exe, root / "nearby.exe", "--xref=8000",
                         "--native-limit=3", f"--native-skip={skip}", "--json=v1"], env=env))
        assert page["lines"] == expected[0x8000][skip:skip + 3]
        assert page["limited"] == (skip + 3 < 700)

    # The first frame crosses into a second group in the same target bucket.
    # Its variable gap stream must stay inside that frame's payload.
    data = fresh()[:0x200]
    struct.pack_into("<H", data, 0x86, 1)
    struct.pack_into("<I", data, 0x98 + 56, 0x70000000)
    targets = [0x60001000 + 7 * i + (i % 2) for i in range(289)]
    expected = {}
    for i in range(len(targets)):
        target = targets[i * 73 % len(targets)]
        source = 0x1000 + i * 7
        expected[target] = line(source, "address")
        data.extend(relative(bytes.fromhex("48 8d 05"), source, target))
    data.append(0xc3)
    size = len(data) - 0x200
    struct.pack_into("<III", data, section + 8, size, 0x1000, size)
    old = set(cache_dir.rglob("*.qix"))
    rows = query(data, "offsets", *(f"{target:x}" for target in targets))
    assert all(row["lines"] == [expected[target]] for row, target in zip(rows, targets))
    index, = set(cache_dir.rglob("*.qix")) - old
    original = index.read_bytes()
    assert struct.unpack_from("<I", original, 32) == (2,)
    first_row, second_row, payload_start = 60, 76, 92
    fmt, = struct.unpack_from("<I", original, first_row + 12)
    assert fmt & (1 << 27) and struct.unpack_from("<I", original, payload_start + 4) == (7,)
    next_block, = struct.unpack_from("<I", original, second_row + 8)
    for field, value in ((second_row + 8, next_block - 1), (payload_start, 0xffffffff),
                         (payload_start + 4, 0), (payload_start + 4, 0xffffffff), (first_row + 12, fmt | (1 << 15))):
        damaged = bytearray(original)
        struct.pack_into("<I", damaged, field, value)
        index.write_bytes(damaged)
        row = json.loads(subprocess.check_output([exe, root / "offsets.exe", f"--xref={targets[0]:x}", "--json=v1"], env=env))
        assert row["lines"] == [expected[targets[0]]] and index.read_bytes() == original

    # An altered version marker invalidates the enclosing integrity seal.
    packed_v7 = b"ARXREF07" + original[8:]
    index.write_bytes(packed_v7)
    inputs = "".join(f"{target:x}\n" for target in targets).encode()
    result = subprocess.check_output([exe, root / "offsets.exe", "--json=v1", "--xref=-"], input=inputs, env=env)
    assert list(map(json.loads, result.splitlines())) == rows and index.read_bytes() == original
    # Build a version 6 byte-aligned frame from the known PE addresses.
    # Each source occupies two bytes, with two final padding bytes.
    # The legacy record lacks a seal and must be rebuilt.
    legacy = bytearray(original[:payload_start])
    legacy[:8] = b"ARXREF06"
    for i, chunk in enumerate((targets[:256], targets[256:])):
        offsets = [expected[t]["rva"] for t in chunk]
        low = min(offsets)
        fmt = (1 << 28) | (1 << 19) | (3 << 16) | len(chunk)
        struct.pack_into("<II", legacy, first_row + i * 16 + 8, len(legacy) - payload_start, fmt)
        legacy.extend(struct.pack("<I", low))
        legacy.extend(b"".join((s - low).to_bytes(2, "little") for s in offsets))
        legacy.extend(bytes(2))
        legacy.extend(b - a for a, b in zip(chunk, chunk[1:]))
    index.write_bytes(legacy)
    result = subprocess.check_output([exe, root / "offsets.exe", "--json=v1", "--xref=-"], input=inputs, env=env)
    assert list(map(json.loads, result.splitlines())) == rows and index.read_bytes() == original

    # Keep the grid for mostly seven-byte slots even when the first source and
    # a few subsequent sources begin one byte later. Exercise variable target
    # gaps, two block lengths, and recovery from a malformed exception table.
    mixed = bytearray(data)
    shifted = {0, 63, 127, 191, 255, 281}
    for i in shifted:
        mixed[0x200 + 7 * i] = 0x90
        target = targets[i * 73 % len(targets)]
        expected[target] = line(0x1001 + 7 * i, "address")
    old = set(cache_dir.rglob("*.qix"))
    rows = query(mixed, "mixed-offsets", *(f"{target:x}" for target in targets))
    assert [row["lines"] for row in rows] == [[expected[t]] for t in targets]
    index, = set(cache_dir.rglob("*.qix")) - old
    original = index.read_bytes()
    fmt, = struct.unpack_from("<I", original, first_row + 12)
    assert fmt & (1 << 26) and fmt & (1 << 27)
    width = 1 + ((fmt >> 9) & 31)
    table = payload_start + 8 + 4 * ((256 * width + 31) // 32)
    common, exceptions = original[table:table + 2]
    assert common < 7 and 2 <= exceptions < 8
    for position, byte in ((table, 7), (table + 1, 0), (table + 1, 255),
                           (table + 3, 7), (table + 3, common), (table + 4, original[table + 2])):
        damaged = bytearray(original)
        damaged[position] = byte
        index.write_bytes(damaged)
        row = json.loads(subprocess.check_output([exe, root / "mixed-offsets.exe", f"--xref={targets[0]:x}",
                                                  "--json=v1"], env=env))
        assert row["lines"] == [expected[targets[0]]] and index.read_bytes() == original

    # Export ordinals, TLS and Guard CF supply roots without fabricating calls.
    data = fresh()
    struct.pack_into("<I", data, 0x98 + 16, 0)
    directories(data, 0, 0x2000, 0x40)
    struct.pack_into("<I", data, 0x414, 5)
    struct.pack_into("<I", data, 0x41c, 0x2040)
    struct.pack_into("<5I", data, 0x440, 0x1010, 0, 0x2030, 0x2110, 0x1010)
    directories(data, 9, 0x2060, 40)
    struct.pack_into("<Q", data, 0x478, base + 0x2090)
    struct.pack_into("<Q", data, 0x490, base + 0x1020)
    directories(data, 10, 0x20b0, 148)
    struct.pack_into("<I", data, 0x4b0, 148)
    struct.pack_into("<QQI", data, 0x530, base + 0x2160, 2, 0x10000400)
    struct.pack_into("<IBIB", data, 0x560, 0x1030, 0, 0x1040, 1)
    for ip in (0x1010, 0x1020, 0x1030, 0x1040):
        code(data, ip, relative(b"\x48\x8d\x05", ip, 0x2190) + b"\xc3")
    row, empty = query(data, "roots", "2190", "1030")
    assert row["lines"] == [line(ip, "address") for ip in (0x1010, 0x1020, 0x1030)], row
    assert "TLS callbacks=1" in row["scope"] and "CFG targets=1" in row["scope"]
    assert empty["lines"] == [] and empty["coverage"] == "partial" and not empty["limited"]
    direct = json.loads(subprocess.check_output([exe, root / "roots.exe", "--xref=2190", "--json=v1"], env=env))
    assert direct["lines"] == row["lines"] and direct["coverage"] == row["coverage"]
    # Partial metadata in each table must preserve other valid discoveries.
    struct.pack_into("<I", data, 0x414, 0xffffffff)
    struct.pack_into("<Q", data, 0x478, base + 0x21fc)
    struct.pack_into("<Q", data, 0x538, 1 << 48)
    directories(data, 3, 0x21fc, 13)
    bad, = query(data, "truncated", "2190")
    assert bad["coverage"] == "partial"
    assert all(t in bad["scope"] for t in ("truncated .pdata", "incomplete exports", "incomplete TLS", "incomplete CFG")), bad
