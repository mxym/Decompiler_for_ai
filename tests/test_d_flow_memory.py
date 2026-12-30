"""Byte-precise stack definitions and matching argument spills across joins."""
import struct
import sys
import tempfile
from pathlib import Path

from test_d_flow_ssa import fixture
from test_sys_core_dataflow import session, text


def spills(exe, path):
    pe = path.suffix == ".dll"
    source = "rcx" if pe else "rdi"
    store = "48898c24" if pe else "4889bc24"
    disp = lambda i: struct.pack("<i", 32 + 8*i).hex()
    # Five hundred simultaneously live pointer-sized stack locations.
    prefix = "4881ec08110000 " + "".join(store + disp(i) for i in range(500))
    suffix = "488b8424" + disp(499) + " 8b400c 4881c408110000"
    save = 0x1000 + len(bytes.fromhex(prefix)) - 8

    def run(body, compact=False):
        ip = fixture(path, prefix + body + suffix) - len(bytes.fromhex(suffix))
        field, slot, reg, after = session(
            exe, path, "fields 1000", f"origin {ip:x},mem64[rsp+0xfb8]",
            f"origin {ip+8:x},rax", "fields 1000", compact=compact)
        assert field == after, (field, after)
        if field["lines"]:
            assert [row["rva"] for row in field["lines"]] == [ip+8], field
        return field, slot, reg

    for compact in (False, True):
        for body in ("85c0 7401 90", "85d2 7501 90 85f6 75f7",
                     "85c0 7408 c68424b70f000001", "85c0 7408 c68424c00f000001"):
            field, slot, reg = run(body, compact)
            assert text(field) == ["arg1+0xc read32"], field
            assert text(slot)[0].startswith(f"mov [rsp+0xFB8], {source}"), slot
            assert [row["rva"] for row in slot["lines"]] == [save], slot
            assert reg["lines"][-1]["rva"] == save, reg

    # The same input on two physical stores is still one field identity.
    # Different inputs must remain separate stores without inventing one.
    for write, same in ((store, True), ("48899424", False)):
        field, slot, _ = run("85c0 7408 " + write + disp(499))
        assert text(field) == (["arg1+0xc read32"] if same else []), field
        assert [row["rva"] for row in slot["lines"]] == [save, save+12], slot

    # Partial writes at either end, an arbitrary alias, a frame alias and
    # an incompatible stack depth on one edge each invalidate the proof.
    for body in ("85c0 7408 c68424b80f000001", "85c0 7408 c68424bf0f000001",
                 "85c0 7402 8910", "488d8424b80f0000 85c0 7402 8910", "85c0 7404 4883ec08"):
        field, slot, reg = run(body)
        assert not field["lines"] and not slot["lines"], (body, field, slot)
        assert all(row["rva"] != save for row in reg["lines"]), (body, reg)


def call_spills(exe, path):
    from test_sys_core_dataflow import program

    def offset(i):
        return struct.pack("<i", 32 + 8*i)

    # The verified leaf clobbers the volatile argument. All 500 private
    # copies survive, each dereferenced at a different member offset.
    saves = bytes.fromhex("4881ec08110000") + b"".join(
        bytes.fromhex("48899424") + offset(i) for i in range(500))
    last = bytes.fromhex("488b8424") + offset(499)
    reloads = b"".join(bytes.fromhex("488b8424") + offset(i) + bytes.fromhex("8b80") +
                       struct.pack("<i", 4*(i+4)) for i in range(499))

    def install(before="", after=b"", callee="31c931d2c3"):
        pre = saves + bytes.fromhex(before)
        call = b"\xe8" + struct.pack("<i", 0x1010 - 0x1020 - len(pre) - 5)
        body = pre + call + after + last + bytes.fromhex("8b400c 4881c408110000 c3")
        data, addresses = program([b"\xc3", bytes.fromhex(callee), body])
        assert addresses[1:] == [0x1010, 0x1020]
        path.write_bytes(data)
        return 0x1020 + len(pre) + 5 + len(after)

    ip = install(after=reloads)
    expected = [f"arg2+0x{4*(i+4):x} read32" for i in range(499)] + ["arg2+0xc read32"]
    for compact in (False, True):
        cold, reg, warm = session(exe, path, "fields 1020 512", f"origin {ip+8:x},rax",
                                  "fields 1020 512", compact=compact)
        assert text(cold) == expected and cold == warm and not cold["limited"], (len(text(cold)), cold["scope"])
        assert "entry rdx (Win64 arg2)" in text(reg)[-1], reg
    # The phi selects an identity, not a physical writer. Expose both
    # writers to origin even when the field identity is ambiguous.
    for src, same in (("48899424", True), ("48898c24", False)):
        ip = install(before="85d2 7408 " + src + offset(499).hex())
        field, reg = session(exe, path, "fields 1020", f"origin {ip+8:x},rax")
        assert text(field) == (expected[-1:] if same else []), field
        assert [r["rva"] for r in reg["lines"][1:]] == [ip-25, ip-13], reg

    put = "48898424b80f0000 "
    pick = "480f458424b80f0000 "
    for tail, valid in (
            (last.hex() + put + "85d2 75ec", True),   # register / memory cycle
            (last.hex() + pick + put, True),         # same input on both arms
            (pick + put, False),                     # unknown previous RAX
            ("85d2 7401 90 " * 1024, True),
            ("85d2 7408 c68424b70f000000", True),    # adjacent byte before
            ("85d2 7408 c68424b80f000000", False),
            ("85d2 7408 c68424bf0f000000", False),
            ("85d2 7408 c68424c00f000000", True),    # adjacent byte after
            ("8910", False)):
        install(after=bytes.fromhex(tail))
        field, = session(exe, path, "fields 1020")
        assert text(field) == (expected[-1:] if valid else []), (tail[:32], field)

    for leaf in ("8910c3", "48894c2428c3"):
        ip = install(callee=leaf)
        field, reg = session(exe, path, "fields 1020", f"origin {ip+8:x},rax")
        assert not text(field) and len(text(reg)) == 1, (leaf, field, reg)


def callee_frames(exe, path):
    from test_sys_core_abi import framed_elf
    from test_sys_core_dataflow import program

    win = path.suffix == ".dll"
    mov, lea, adjust, store = (("4889c8", "488d01", "488d41", "8911") if win else
                               ("4889f8", "488d07", "488d47", "8917"))

    def install(body, ptr, slot=32):
        prefix = bytes.fromhex(f"4883ec68 c74424{slot:02x} 78563412 488d{'4c' if win else '7c'}24{ptr:02x}")
        end = bytes.fromhex(f"8b5424{slot:02x} 4883c468 c3")
        entry, helper = 0x1000, 0x1040
        use = entry + len(prefix) + 5
        caller = prefix + b"\xe8" + struct.pack("<i", helper-use) + end
        if win:
            data, starts = program([caller.ljust(64, b"\xcc"), body])
            assert starts == [entry, helper]
        else:
            data = framed_elf({entry: caller, helper: body})
        path.write_bytes(data)
        return use, helper

    # Both incoming aliases designate the same caller object. A later
    # loop iteration can change its address, including by one byte.
    joined = f"85d2 7405 {mov} eb03 {lea} 8910"
    for body, ptr, known in (
            (joined, 36, True), (joined, 35, False),
            (joined, 104, False),                 # beyond the caller allocation
            (f"85d2 7402 {store}", 48, True),
            (f"{mov} 8910 {adjust}00 ffca 75f6", 48, True),
            (f"{mov} 8910 {adjust}f0 ffca 75f6", 48, False),
            (f"85d2 7405 {mov} eb04 {adjust}f3 8910", 48, False),
            ("85d2 7403 884500", 48, False),       # saved BP changed
            ("85d2 7404 4883ec08", 48, False),     # incompatible depths
            ("90 "*160 + store, 48, True)):
        use, helper = install(bytes.fromhex("55 4889e5 " + body + " 5d c3"), ptr)
        query = f"origin {use:x},mem32[rsp+32]"
        direct, via, _, warm = session(exe, path, query, f"origin {use+4:x},edx",
                                       f"asm func:{helper:x} 8", query, compact=True)
        assert direct == warm and not direct["limited"], direct
        assert text(direct) == (["u32(0x12345678)"] if known else []), (body, direct)
        assert [row["rva"] for row in via["lines"]] == ([use, 0x1004] if known else [use]), via
        assert ("stack value unresolved" in via["scope"]) != known, via

    # A home store is distinct from the pushed return address. Its gap
    # cannot hide even one byte of overlap with the queried dword.
    if win:
        for slot, known in ((12, True), (13, False), (16, False), (20, True)):
            use, _ = install(bytes.fromhex("85d2 7404 89542418 c3"), 48, slot)
            value, = session(exe, path, f"origin {use:x},mem32[rsp+{slot}]")
            assert bool(value["lines"]) == known, (slot, value)


def mixed_exits(exe, path):
    from test_native_query import image

    # Two local case bodies and a default in a second runtime function.
    # A physical table slot can also select that external default.
    def install(target, prefix=""):
        data = image()
        data[0x200:0x300] = b"\xcc" * 256
        data[0x200] = 0xc3
        code = bytearray.fromhex(prefix + " 4c8b542428 418b4204 83f903")
        code += bytes([0x77, 0x70-len(code)-2]) + bytes.fromhex("89c9 4c8d05")
        code += struct.pack("<i", 0x2000-0x1010-len(code)-4)
        code += bytes.fromhex("49630488 4c01c0 ffe0")
        data[0x210:0x210+len(code)] = code
        data[0x240:0x245] = bytes.fromhex("418b4208 c3")
        data[0x250:0x255] = bytes.fromhex("418b420c c3")
        data[0x280] = 0xc3
        data[0x4c0] = 1
        struct.pack_into("<II", data, 0x98+136, 0x20d0, 24)
        struct.pack_into("<6I", data, 0x4d0, 0x1010, 0x1070, 0x20c0, 0x1080, 0x1081, 0x20c0)
        struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in (0x1040, target, 0x1050, 0x1050)))
        path.write_bytes(data)

    expected = [f"*[entry_rsp+0x28]+0x{x:x} read32" for x in (4, 8, 12)]
    for target in (0x1040, 0x1080):
        install(target)
        for compact in (False, True):
            field, body, warm = session(exe, path, "fields 1010", "explain detail=full 1010 64", "fields 1010", compact=compact)
            assert text(field) == expected and field == warm, field
            assert "switch (" in str(body["lines"]) and "partial" not in body["scope"], body
    for target, prefix in ((0x1080, "c644242f00"),  # damaged input
                           (0x1021, ""),            # interior of an instruction
                           (0x2000, "")):           # invalid destination
        install(target, prefix)
        field, = session(exe, path, "fields 1010")
        assert not text(field) and ("partial" in field["scope"]) == (not prefix), field


def incoming_reads(exe, path):
    from test_sys_core_dataflow import program
    # All inputs are physical observations. No signature or debug
    # information is supplied, including on the wider accesses.
    pairs = (
        ("0fb6442428 0fb6442428 01c8", 8, 5),
        ("0fb7442428 0fb7442428 01c8", 16, 5),
        ("488b442428 488b442428 4801c8", 64, 5),
        ("448b542428 8b442428 4531d2 01c8", 32, 5),  # independent XOR after the second read
        ("448b542428 8b442428 4589ca 01c8", 32, 5),
        ("8b442428 0f1fc0 8b442428 01c8", 32, 7),  # encoded ModR/M registers are padding
    )
    blocked = (
        "8b442428 8d08 8b442428 01c8",             # LEA uses the prior pointer
        "448b542428 8b442428 664589ca 01c8",         # low word only
        "448b542428 8b442428 4401d0 4589ca 01c8",   # old value still used
        "448b542428 450fb6ca 4589ca 8b442428 01c8", # earlier byte copy
        "488b442428 488b442428 488b542428 4801d0",   # additional memory effect
    )
    bodies = [code for code, _, _ in pairs] + list(blocked)
    data, entries = program([b"\xc3"] + [bytes.fromhex(code+" c3") for code in bodies])
    path.write_bytes(data)
    for compact in (False, True):
        commands = []
        for ip in entries[1:len(pairs)+1]:
            commands.extend((f"explain {ip:x} 1", "asm @1 1", f"explain {ip:x} 1 1", "asm @1 1",
                             f"explain detail=full {ip:x} 8", f"explain {ip:x} 1"))
        commands.extend(f"explain {ip:x} 16" for ip in entries[len(pairs)+1:])
        replies = session(exe, path, *commands, compact=compact)
        for i, row in enumerate(replies):
            if "scope_ref" in row:
                assert compact and i and row.pop("scope_ref") == "prev"
                row["scope"] = replies[i-1]["scope"]
        rows = iter(replies)
        for ip, (_, width, delta) in zip(entries[1:], pairs):
            a, first, b, second, full, warm = (next(rows) for _ in range(6))
            assert a == warm and a["limited"] and not b["limited"], (a, b)
            marker = f"mem{width}[rsp+40]"
            assert text(a)[0].replace(" ", "") == "v1="+marker, a
            assert marker in text(b)[0].replace(" ", ""), b
            assert text(full)[0].replace(" ", "").count(marker) == 2 and "arg5" not in str(full), full
            for page, raw, where in ((a, first, ip), (b, second, ip+delta)):
                assert page["lines"][0]["rva"] == raw["lines"][0]["rva"] == where, (page, raw)
                assert "[rsp+0x28]" in text(raw)[0], raw
        rest = list(rows)
        assert len(rest) == len(blocked)
        assert all("v1=mem" not in str(item).replace(" ", "") for item in rest), rest
        assert text(rest[-1])[0].replace(" ", "").replace("0x28", "40").count("[rsp+40]") == 3, rest[-1]


def scheduled_values(exe, path):
    from test_sys_core_dataflow import program

    pe = path.suffix == ".dll"
    save, cond = ("894c2420", "4585c0") if pe else ("897c2420", "85d2")

    def run(body):
        code = bytes.fromhex("4883ec28" + save) + body + bytes.fromhex("4883c428")
        if pe:
            data, entries = program([b"\xc3", code+b"\xc3"])
            path.write_bytes(data)
            ip = entries[-1]
        else:
            fixture(path, code.hex())
            ip = 0x1000
        query = f"explain {ip:x} 512"
        cold, full, warm = session(exe, path, query, f"explain detail=full {ip:x} 512", query)
        assert cold == warm and not full["limited"] and not cold["limited"], (cold, full)
        return "\n".join(text(cold))

    def nested(depth, inner="90", tail=""):
        code = bytes.fromhex(inner)
        test = bytes.fromhex(cond + "0f84")
        for _ in range(depth):
            code = test + struct.pack("<i", len(code)) + code
        return bytes.fromhex("8b02" if pe else "8b06") + code + bytes.fromhex(tail+"03442420")

    # 1,024 nested choices all read one immutable value. No copies
    # belong to the unused arms. A later real choice must still bind.
    simple = "v1 = mem32[arg2]\nreturn u32(v1 + arg1)"
    assert run(nested(2)) == run(nested(1024)) == simple
    assert run(nested(32, tail=cond+"740383c001")) == (
        "v1 = mem32[arg2]\nreturn u32(((u32(arg3) == 0) ? v1 : u32(v1 + 1)) + arg1)")
    # A possible partial alias prevents reusing the pre-branch spill.
    assert "rsp+32" in run(nested(32, inner="c644242101"))
    # Do not inherit the flags of the last arm visited at a join.
    assert "rsp+32" in run(nested(32, inner="31c0", tail="0f44c1" if pe else "0f44c7"))

    # Pruning an unused register choice must preserve the later full
    # definition, without skipping validation of either arm.
    def overwritten(arm):
        action = bytes.fromhex(arm)
        copy = bytes.fromhex("89c8" if pe else "89f8")
        return copy + bytes.fromhex(cond+"74") + bytes([len(action)]) + action + copy + bytes.fromhex("03442420")

    assert run(overwritten("01d0" if pe else "01f0")) == "return u32(arg1 * 2)"
    assert "rsp+32" in run(overwritten("4401d0"))  # read of undefined R10D

    def loop_body(update="03442420", snapshot="4189c2", seed="31c0"):
        start = bytes.fromhex(seed + ("4589c1" if pe else "4189d1"))
        action = bytes.fromhex(update)
        body = bytes.fromhex(snapshot+"4585c9 74") + bytes([len(action)]) + action
        body += bytes.fromhex("41ffc1" + ("4139d1" if pe else "4139f1"))
        return start + body + b"\x72" + struct.pack("b", -len(body)-2) + bytes.fromhex("4401d0")

    # A conditional update in the loop needs both a select and a
    # back-edge phi. The post-test sees new values, R10D the old one.
    assert run(loop_body()) == (
        "v1 = 0\nv2 = u32(arg3)\ndo {\n v3 = v1\n"
        " (v1, v2) = (((v2 == 0) ? v1 : u32(v1 + arg1)), u32(v2 + 1))\n"
        "} while (u32(v2) < u32(arg2))\nreturn u32(v1 + v3)")
    assert "rsp+32" in run(loop_body("4189c2 03442420", ""))  # missing R10D on one path
    assert "rsp+32" in run(loop_body(seed=""))                # missing EAX on entry


def packed_reads(exe, path):
    from test_sys_core_dataflow import program
    pe = path.suffix == ".dll"
    dst, src, sink = ("41", "d0", "51") if pe else ("47", "f0", "57")

    def run(count, op="01", gap="", second=1, signed=False, extra=""):
        # Read consecutive bytes in order, interleaving shift/merge.
        rex, high = ("48", "4c") if count > 4 else ("", "44")
        code = "c7" + dst + "10 01000000 4889" + src + rex + ("0fbe" if signed else "0fb6") + "10 " + gap
        for index in range(1, count):
            code += high + "0fb640" + f"{second+index-1:02x}" + rex + "c1e208" + high + op + "c2 "
        code += extra + rex + "89" + sink + "18 31c0"
        if pe:
            data, entries = program([b"\xc3", bytes.fromhex(code + " c3")])
            path.write_bytes(data)
            entry = entries[-1]
        else:
            fixture(path, code)
            entry = 0x1000
        cold, full, warm = session(exe, path, f"explain {entry:x}", f"explain detail=full {entry:x}", f"explain {entry:x}")
        assert cold == warm and not cold["limited"] and not full["limited"], (cold, full)
        return text(cold)[0], text(full)[0]

    # A byte shifted by 24 bits or more needs widening before the
    # shift. Keep each byte load, its address and its evaluation order.
    for count, op, expected in (
            (2, "01", "u32(v1<<8|mem8[arg2+1])"),
            (3, "09", "u32(v1<<16|v2<<8|mem8[arg2+2])"),
            (4, "31", "u32(u32(v1)<<24|v2<<16|v3<<8|mem8[arg2+3])"),
            (8, "01", "u64(u64(v1)<<56|u64(v2)<<48|u64(v3)<<40|u64(v4)<<32|u64(v5)<<24|"
                       "v6<<16|v7<<8|mem8[arg2+7])")):
        brief, full = run(count, op)
        assert expected in brief, brief
        for body in (brief, full):
            offsets = ["mem8[arg2]"] + [f"mem8[arg2+{i}]" for i in range(1, count)]
            positions = [body.index(value) for value in offsets]
            assert sorted(positions) == positions and body.count("mem8[") == count, body
            assert "u32(u32(u32(" not in body and "u64(u64(u64(" not in body, body

    # An intervening store may alias the second read. Also reject
    # crossing another observation, a gap, a repeated byte, sign-fill
    # or another consumer. Partial chains must keep their arithmetic.
    store = "c7" + dst + "14 01000000 "
    for options in (dict(gap=store), dict(gap="448b4801 "), dict(second=2), dict(second=0),
                    dict(signed=True), dict(extra="4401c2 ")):
        brief, full = run(2, **options)
        assert "|" not in brief + full, (options, brief, full)
        if options.get("gap") == store:
            assert brief.index("mem8[arg2]") < brief.index("mem32[arg1+20]") < brief.index("mem8[arg2+1]"), brief
        if options.get("signed"):
            assert "i8(" in brief, brief

    for shift, expected in (("ea", "u32(u32(u32(u32(mem8[arg2] + 1) << 4) + 2) >> 8)"),
                            ("fa", "u32(i32(u32(u32(u32(mem8[arg2] + 1) << 4) + 2)) >> 8)")):
        brief, _ = run(1, extra=f"83c201 c1e204 83c202 c1{shift}08 ")
        assert expected in brief, brief


def scalar_calls(exe, path):
    from test_sys_core_abi import framed_elf
    from test_sys_core_dataflow import program

    pe = path.suffix == ".dll"
    convert = "89c1" if pe else "89c7"

    def chain(entry, targets, count):
        body = bytearray.fromhex("4883ec28" if pe else "4883ec08")
        for i in range(count):
            if i:
                body.extend(bytes.fromhex(convert))
            body.append(0xe8)
            body.extend(struct.pack("<i", targets[i % len(targets)] - entry - len(body) - 4))
        body.extend(bytes.fromhex("83c002 4883c428 c3" if pe else "83c002 4883c408 c3"))
        return bytes(body)

    # More than eight uses of one decoded helper. Every physical call
    # remains a separate effect, including the one used by the return.
    entry, target = (0x1020, 0x1010) if pe else (0x1000, 0x1080)
    body = chain(entry, [target], 12)
    child = bytes.fromhex("8d4101 c3" if pe else "8d4701 c3")
    if pe:
        data, ips = program([b"\xc3", child, body])
        assert ips[1:] == [target, entry]
        path.write_bytes(data)
    else:
        path.write_bytes(framed_elf({entry: body, target: child}))
    for compact in (False, True):
        query = f"explain {entry:x} 64"
        cold, full, _, warm = session(exe, path, query, f"explain detail=full {entry:x} 64",
                                      f"asm func:{target:x} 8", query, compact=compact)
        assert cold == warm, cold
        code = "\n".join(text(cold))
        name = f"sub_{target:x}"
        assert code.count(name) == 12 and f"return u32({name}(v11) + 2)" in code, cold
        detail = "\n".join(text(full))
        assert detail.count(f"call(+0x{target:x},") == 12 and "return u32(v12 + 2);" in detail, full
    if not pe:
        return

    from test_native_scalar_ssa import call_body, caller
    for body, valid in (
            ("85c9 7404 89c8 eb02 31c0 83c001", True),  # both arms define EAX
            ("85c9 7402 89c8", False),                 # one path returns old RAX
            ("7402 89c8 89c8", False),                 # unknown incoming flags
            ("89c8 0fafc1 7402 89c8", False),          # IMUL leaves ZF undefined
            ("83c101 4889c8", True),                   # RMW defines ECX and high zero
            ("80c101 4889c8", False),                  # modifying CL leaves high RCX unknown
            ("89c8 e800000000", False),                # a nested call is no leaf
            ("89c8" + "83c001"*200, True)):
        inner = "55 4889e5 894d10 " + body + " 5dc3"
        row = call_body(exe, path, caller, inner)
        assert ("ecx=v2" in row) == valid, (body[:24], row)

    # Normalize both bases and prove each loaded byte on every arm.
    for body, valid in (("", False), ("894dfc", True), ("66894dfc", False),
                        ("66894dfc 66894dfe", True), ("894dfc 884dfe", True),
                        ("85c9 7406 894c240c eb03 894dfc", True), ("85c9 7404 894c240c", False)):
        inner = "55 4889e5 4883ec10 894d10 " + body + " 8b44240c 4883c410 5dc3"
        row = call_body(exe, path, caller, inner)
        assert ("ecx=v2" in row) == valid, (body, row)

    # One-entry LRU hits and deliberate eviction have identical cost.
    # Insufficient caller work must not poison a later short query.
    child = bytes.fromhex("894c2408 8b442408" + "83c001"*180 + "c3")
    _, ips = program([b"\xc3", child, child, b"\xc3"])
    main, targets = ips[-1], ips[1:3]
    for used in (targets[:1], targets):
        for count, valid in ((12, True), (100, False)):
            prefix = [b"\xc3", child, child, chain(main, used, count)]
            _, layout = program(prefix + [b"\xc3"])
            data, entries = program(prefix + [chain(layout[-1], targets[:1], 1)])
            assert entries[:4] == ips
            path.write_bytes(data)
            query = f"explain {main:x} 512"
            first, after, again = session(exe, path, query, f"explain {entries[-1]:x}", query)
            assert first == again and ("return " in text(first)[0]) == valid, first
            assert "return u32(v0 + 2)" in text(after)[0], after


def scalar_operands(exe, path):
    from test_sys_core_dataflow import program

    pe = path.suffix == ".dll"
    first, other = ("894c2420", "89542420") if pe else ("897c2420", "89742420")
    test = "4585c0" if pe else "85d2"

    def install(body):
        code = bytes.fromhex("4883ec28" + body + "4883c428")
        if pe:
            data, ips = program([b"\xc3", code+b"\xc3"])
            path.write_bytes(data)
            entry = ips[-1]
        else:
            fixture(path, code.hex())
            entry = 0x1000
        return entry, entry+len(code)-8

    # One use, two memory operands. The skipped full overwrite needs
    # the earlier store even if no instruction read it before the Jcc.
    local = "local1 = u32(arg3) != 0 ? u32(arg2) : u32(arg1)"
    for before, tail, result in (("", "8b442420", "local1"),
                                 ("8b442420", "03442420", "u32(arg1 + local1)")):
        entry, load = install(first + before + test + "7404" + other + tail)
        for compact in (False, True):
            query = f"explain {entry:x} 64"
            cold, slot, reg, page, raw, warm = session(
                exe, path, query, f"origin {load:x},mem32[rsp+32]", f"origin {load+4:x},eax",
                f"explain {entry:x} 1", "asm @1 1", query, compact=compact)
            assert text(cold) == [local + f"\nreturn u64({result})"] and cold == warm, cold
            assert text(page) == [local] and text(raw)[0].startswith("jz "), (page, raw)
            assert page["lines"][0]["rva"] == raw["lines"][0]["rva"] == load-6
            assert [row["rva"] for row in slot["lines"]] == [entry+4, load-4], slot
            # The saved EAX still sees the exact first version.
            sources = [entry+8, entry+4] if before else [entry+4, load-4]
            assert [row["rva"] for row in reg["lines"]] == [load] + sources, reg

    entry, _ = install(first + "8344242001"*20 + "8b442420")
    rows, = session(exe, path, f"explain {entry:x} 64")
    inputs = ["arg1"] + [f"local{i}" for i in range(1, 20)]
    expected = [f"local{i} = u32({arg} + 1)" for i, arg in enumerate(inputs, 1)]
    assert text(rows)[0].splitlines() == expected + ["return u64(local20)"], rows

    for prefix in (test + "7404" + first, first + test + "7404 88542421"):
        entry, load = install(prefix + "8b442420")
        rows, slot = session(exe, path, f"explain {entry:x} 64", f"origin {load:x},mem32[rsp+32]")
        assert "local1" not in text(rows)[0] and "rsp" in text(rows)[0] and not slot["lines"], (rows, slot)


def scalar_reads(exe, path):
    from test_sys_core_dataflow import program

    pe = path.suffix == ".dll"

    def install(body):
        if not pe:
            fixture(path, body.hex())
            return 0x1000
        data, entries = program([b"\xc3", bytes.fromhex("89c8c3"), body+b"\xc3"])
        path.write_bytes(data)
        return entries[-1]

    # All 500 variables are simultaneously live. Check the displayed
    # arithmetic against the physical first and last stack definitions.
    store = bytes.fromhex("899424" if pe else "89b424")
    offsets = [struct.pack("<i", 32+8*i) for i in range(500)]
    saves = bytes.fromhex("4881ec08110000") + b"".join(store+d for d in offsets)
    uses = b"".join(bytes.fromhex("038424")+d for d in offsets)
    finish = bytes.fromhex("4881c408110000")
    select = bytes.fromhex(("89c8 85c9" if pe else "89f8 85ff") + "7405 b82a000000")
    diamonds = bytes.fromhex("85d2 7401 90") * 1024
    variants = [select, select + bytes.fromhex("85d2 7405 c644242401"), select + diamonds]
    if pe:
        variants.append(b"\xe8"+struct.pack("<i", 0x1010-0x1020-len(saves)-5))
    for middle in variants:
        entry = install(saves+middle+uses+finish)
        first = entry+len(saves)+len(middle)
        last = first+len(uses)-7
        for compact in (False, True):
            brief, a, full, b, warm = session(
                exe, path, f"explain {entry:x} 512", f"origin {first:x},mem32[rsp+32]",
                f"explain detail=full {entry:x} 512", f"origin {last:x},mem32[rsp+0xfb8]", f"explain {entry:x} 512",
                compact=compact)
            assert brief == warm
            for row in (brief, full):
                body = "\n".join(text(row))
                assert body.count("arg2") == len(offsets) and "return " in body and "rsp" not in body, body[:128]
                assert not row["limited"]
            assert [r["lines"][0]["rva"] for r in (a, b)] == [entry+7, entry+len(saves)-7], (a, b)
            assert all("arg2)" in text(r)[0] for r in (a, b)), (a, b)

    # A single store in one arm is insufficient, even across many
    # unrelated joins. A real preceding assignment supplies the bypass.
    test = bytes.fromhex("85c97407" if pe else "85ff7407")
    old = bytes.fromhex("898c24" if pe else "89bc24") + offsets[0]
    for prior in (b"", old):
        body = bytes.fromhex("4883ec48") + prior + test + store + offsets[0] + diamonds[:450]
        entry = install(body + bytes.fromhex("8b442420 4883c448"))
        brief, slot = session(exe, path, f"explain {entry:x} 512", f"origin {entry+len(body):x},mem32[rsp+32]")
        if prior:
            assert text(brief) == ["return ((u32(arg1) == 0) ? u32(arg1) : u32(arg2))"], brief
            assert [row["rva"] for row in slot["lines"]] == [entry+4, entry+15], slot
        else:
            assert not text(slot) and "rsp" in str(brief), (slot, brief)

    if pe:
        # Expand a natural loop without changing its live updates.
        from test_native_scalar_ssa import loop
        head, tail = bytes.fromhex(loop).split(bytes.fromhex("eb0e"))
        core, end = tail.split(bytes.fromhex("72ea"))
        body, check = core[:14]+diamonds[:2500], core[14:]
        expanded = (head + b"\xe9" + struct.pack("<i", len(body)) + body + check +
                    b"\x0f\x82" + struct.pack("<i", -6-len(body)-len(check)) + end)
        data, ips = program([b"\xc3", bytes.fromhex(loop), expanded])
        path.write_bytes(data)
        small, large = session(exe, path, *(f"explain {ip:x} 128" for ip in ips[1:]))
        assert text(small) == text(large) and "(v1, v2)" in str(large) and "rbp" not in str(large), large

    # The same dword through RBP and RSP. An adjacent byte may be
    # ignored, but a one-byte overlap on any path forbids substitution.
    start = bytes.fromhex("55 4889e5 4883ec20 " + ("8955f8" if pe else "8975f8")) + select
    end = bytes.fromhex("03442418 4883c420 5d")
    for update, exact in (("", True), ("c644241c00", True), ("c644241b00", False),
                          ("85d2 7405 c644241800", False)):
        entry = install(start+bytes.fromhex(update)+end)
        body, = session(exe, path, f"explain {entry:x}")
        line = "\n".join(text(body))
        assert ("+ arg2)" in line) == exact and ("rsp" in line) != exact, line

    if pe:
        # An object write can alias the caller's homes. RDX may point
        # at the home just written by the first instruction.
        entry = install(bytes.fromhex("4883ec28 894c2430 8912 8b442430 4883c428"))
        body, = session(exe, path, f"explain {entry:x}")
        assert "return u32(arg1)" not in str(body) and "rsp+48" in str(body), body


def reuse(exe, path):
    # Alternate two uses in one block, return to earlier positions,
    # then revisit them after more than one cache's worth of blocks.
    pre = "4883ec48 48894c2420 4889542428 "
    body = "85c0 7401 90 488b442420 4c8b442428 "
    fixture(path, pre + body*80)
    base = 0x1000 + len(bytes.fromhex(pre)) + 5
    queries = []
    for n in range(80):
        ip = base + n*len(bytes.fromhex(body))
        queries += [f"origin {ip:x},mem64[rsp+32]", f"origin {ip+5:x},mem64[rsp+40]",
                    f"origin {ip+5:x},rax"]
    queries += queries[:3]
    forward = session(exe, path, *queries)
    reverse = session(exe, path, *reversed(queries))[::-1]
    assert forward == reverse and forward[:3] == forward[-3:]
    for a, b, c in zip(forward[::3], forward[1::3], forward[2::3], strict=True):
        assert [row["rva"] for row in a["lines"]] == [0x1004], a
        assert [row["rva"] for row in b["lines"]] == [0x1009], b
        assert [row["rva"] for row in c["lines"][1:]] == [0x1004], c

    # A later operation may change both the stack depth and a slot's
    # contents. Neither change is visible to an earlier cached use.
    suffix = "85c0 7401 90 488b442420 4883ec08 488b442428 88442428 488b442428"
    end = fixture(path, pre + suffix)
    queries = [f"origin {end-23:x},mem64[rsp+32]", f"origin {end-14:x},mem64[rsp+40]",
               f"origin {end-5:x},mem64[rsp+40]"]
    a, b, c = session(exe, path, *queries)
    assert [a, b, c] == session(exe, path, *reversed(queries))[::-1]
    assert all([row["rva"] for row in value["lines"]] == [0x1004] for value in (a, b)), (a, b)
    assert c["lines"][0]["rva"] == end-9 and "mov [rsp+0x28], al" in text(c)[0], c
    assert any(row["rva"] == 0x1004 for row in c["lines"][1:]), c


def updates(exe, path):
    # Repeated byte updates can need more writes than there are bytes.
    # Keep a may-alias barrier as a negative case.
    clear = "4883ec38 48c7442420 00000000 "
    for change, value in (("804c2420 7f "*65, 127), ("80742420 3c "*64, 0),
                          ("8902 " + "804c2420 7f "*9, None)):
        end = fixture(path, clear + change + "488b442420")
        slot, reg = session(exe, path, f"origin {end-5:x},mem64[rsp+32]", f"origin {end:x},rax")
        if value is None:
            assert not slot["lines"] and len(reg["lines"]) == 1, (slot, reg)
        else:
            assert text(slot)[0].startswith(f"u64({value}) ; stores "), slot
            assert text(reg)[1:] == ["stack value: " + text(slot)[0]], reg


def epochs(exe, path):
    initial = "4883ec48 48894c2420 4829c4 "
    for fresh, fields in (("", []), ("4889542420", [0x100c]),
                          ("4889542420 884c2421", [0x100c, 0x1011, 0x100c]),
                          ("85c0 7401 90", []),
                          ("4889542420 85c0 7401 90", [0x100c]),
                          ("4889542420 85d2 7501 90 85f6 75f7", [0x100c])):
        end = fixture(path, initial + fresh + " 488b442420")
        slot, reg = session(exe, path, f"origin {end-5:x},mem64[rsp+32]", f"origin {end:x},rax")
        assert [row["rva"] for row in slot["lines"]] == fields, slot
        assert [row["rva"] for row in reg["lines"]] == [end-5] + fields, reg


def joins(exe, path):
    prefix = "4883ec48 48894c2420 85c0 7405 4889542420 "
    diamond = "85c0 7401 90 "
    end = fixture(path, prefix + diamond*2500 + "488b442420")
    query = f"origin {end-5:x},mem64[rsp+32]"
    for compact in (False, True):
        cold, reg, first, second, warm = session(
            exe, path, query, f"origin {end:x},rax", query + " 1", "next", query, compact=compact)
        assert [row["rva"] for row in cold["lines"]] == [0x1004, 0x100d], cold
        assert [row["rva"] for row in reg["lines"]] == [end-5, 0x1004, 0x100d], reg
        assert first["lines"] + second["lines"] == cold["lines"] == warm["lines"]
        assert first["scope"] == cold["scope"] and not second["limited"] and not warm["limited"]
        for page in (second, warm):
            if compact and page.get("scope_ref") == "prev":
                continue
            assert page["scope"] == cold["scope"], page

    # The bounded fallback must not substitute a path that missed
    # a different reaching store, even with a warm cache.
    end = fixture(path, prefix + diamond*11200 + "488b442420")
    query = f"origin {end-5:x},mem64[rsp+32]"
    cold, reg, warm = session(exe, path, query, f"origin {end:x},rax", query)
    assert cold == warm and not cold["lines"], cold
    assert [row["rva"] for row in reg["lines"]] == [end-5], reg
    assert all("partial: stack predecessor budget" in row["scope"] for row in (cold, reg))

    # Exhaust the entry proof, then require a distinct full-block visit
    # on a back edge. A changed stack depth must not merge two offsets
    # at the same physical block. A torn overwrite is not a source.
    pre = "4883ec48 " + diamond*11200 + "48894c2420 85c0 7405 4889542420 "
    ip = 0x1000 + len(bytes.fromhex(pre))
    incoming = [ip-14, ip-5]
    for update, expected in (("4883ec08 4883c408", incoming),
                             ("4c89442420", incoming + [ip+5]),
                             ("88442423", []), ("4883ec08", [])):
        loop = bytes.fromhex("488b442420 " + update + " 85ff75")
        fixture(path, pre + loop.hex() + f"{255-len(loop):02x}")
        direct, via = f"origin {ip:x},mem64[rsp+32]", f"origin {ip+5:x},rax"
        a, b, warm = session(exe, path, direct, via, direct)
        assert a == warm and [a, b] == session(exe, path, via, direct)[::-1]
        assert [row["rva"] for row in a["lines"]] == expected, (update, a)
        assert [row["rva"] for row in b["lines"]] == [ip] + expected, (update, b)
        assert all(("partial: stack predecessor budget" in row["scope"]) == (not expected)
                   for row in (a, b)), (a, b)


def elf_contracts(exe, path):
    from test_sys_sysv_paths import imported

    old = "u32(0x123456)"
    filled = "u32(0xabababab) ; memset"
    setup = "488d7c2410 beab000000 ba04000000 "
    for indirect in (False, True):
        def check(name, expected, args=setup, *, offset=16, save=16, after="", **options):
            prefix = f"4883ec30 c74424{save&255:02x} 56341200 " + args
            suffix = after + f" 8b4424{offset&255:02x} 4883c430"
            call = imported(path, name, indirect=indirect, prefix=prefix, after=suffix, **options)
            ip = call + (6 if indirect else 5) + len(bytes.fromhex(after))
            query = f"origin {ip:x},mem32[rsp{offset:+}]"
            slot, reg, warm = session(exe, path, query, f"origin {ip+4:x},eax", query)
            assert slot == warm, (slot, warm)
            if expected is None:
                assert not slot["lines"] and len(reg["lines"]) == 1, (name, slot, reg)
                return
            assert text(slot) == [expected], (name, slot)
            assert all("assumes SysV call frame" in row["scope"] for row in (slot, reg)), (slot, reg)
            witness = slot["lines"][0]["rva"]
            assert witness == (0x1005 if expected == old else ip-3 if after else call), slot
            assert [row["rva"] for row in reg["lines"]] == [ip, witness], reg

        check("strlen", old)
        check("strlen", None, offset=-16, save=-16)  # red zone
        check("memset", filled)
        check("memset", filled, setup + "85ff 7401 90")  # arguments cross a join
        check("memset", None, "488d7c2411 beab000000 ba04000000")  # partial
        check("memset", old, "31d2")  # zero length, no destination needed
        check("memcpy", old, "488d7c240c 488d742418 ba04000000")
        check("memmove", "mov [rax-0x04], edx", "488d7c2414 488d742418 ba04000000", after="8950fc")
        check("wmemcpy", None, "488d7c240c 488d742418 ba02000000")
        check("wmemset", "u32(0x11443322) ; wmemset", "488d7c2410 be11223344 ba02000000", offset=17)
        check("wmemset", None, "488d7c2410 be11223344 ba02000000", offset=21)
        check("__memset_chk", "u32(0xabababab) ; __memset_chk", setup+"b904000000", version="2.3.4")
        check("__memset_chk", None, setup+"b903000000", version="2.3.4")
        check("__memset_chk", None, version="2.3.4")
        for bad in (dict(provider="local.so"), dict(version="2.3.4"), dict(missing=True),
                    dict(defined=True), dict(kind=8)):
            check("memset", None, **bad)


def win_contracts(exe, path):
    from test_native_call_inputs import add_crt_import
    from test_sys_core_dataflow import program

    prefix = bytes.fromhex("4883ec68 c7442428 78563412 488d4c2428 ba11223344 41b802000000")
    call = 0x1000+len(prefix)
    transfer = bytes.fromhex("ff15")+struct.pack("<i", 0x2160-call-6)
    for name in ("wmemset", "memset", "wmemcpy"):
        data, _ = program([prefix + transfer + bytes.fromhex("8b542428 4883c468 c3")])
        add_crt_import(data, "ucrtbase.dll", name)
        path.write_bytes(data)
        slot, reg = session(exe, path, f"origin {call+6:x},mem32[rsp+40]", f"origin {call+10:x},edx")
        if name == "wmemset":  # Win64 wchar_t has two bytes
            assert text(slot) == ["u32(0x22112211) ; wmemset"] and "assumes Win64 call frame" in slot["scope"]
            assert reg["lines"][-1]["rva"] == slot["lines"][0]["rva"] == call, (slot, reg)
        else:
            assert not slot["lines"] and len(reg["lines"]) == 1, (name, slot, reg)


def independent_inputs(exe, path):
    # The pointer loaded on each arm is behind a long chain of joins.
    # Walking it repeatedly may exhaust memory analysis. The immediate
    # register input to *every* outer store should still be available.
    count = 16
    data = bytearray.fromhex("4883ec48 48894c2420" + " 85c0 7401 90 " * 30)
    sites, tails = [], []
    for i in range(count):
        if i + 1 < count:
            data.extend(bytes.fromhex(f"83fa{i:02x} 7512"))
        data.extend(bytes.fromhex("488b442420 0fb600"))
        sites.append(0x1000 + len(data))
        data.extend(bytes.fromhex("4889442428"))
        if i + 1 < count:
            tails.append(len(data))
            data.extend(bytes.fromhex("e900000000"))
    for pos in tails:
        data[pos+1:pos+5] = (len(data)-pos-5).to_bytes(4, "little")
    end = fixture(path, data.hex() + " 488b442428")
    query = f"origin 0x{end-5:x},mem64[rsp+40] 512"
    cold, _, warm = session(exe, path, query, f"origin 0x{end:x},rax", query)
    assert cold == warm and not warm["limited"], warm
    assert [line["rva"] for line in cold["lines"][:count]] == sites, cold
    for row in cold["lines"][:count]:
        assert f"from +0x{row['rva']-3:x}" in row["text"], row
    assert set(ip-3 for ip in sites) <= {x["rva"] for x in cold["lines"][count:]}, cold


def guarded_footprints(exe, path):
    from test_native_switch_closure import fixture as switch_image, emit

    # Both the early JBE and the back edge test the full index used by
    # the same table load. Every case must preserve the caller's slot.
    data = switch_image()
    emit(data, 0, "4883f902 760a 4883e903 4883f902 77f6 488d15 e90f0000 4863048a 4801d0 ffe0")
    emit(data, 0x40, "31c0 c3")
    emit(data, 0x48, "b801000000 c3")
    emit(data, 0x50, "b802000000 c3")
    emit(data, 0x80, "4883ec38 c7442420 78563412 e86fffffff 8b542420 4883c438 c3")
    struct.pack_into("<iii", data, 0x400, *(dest-0x2000 for dest in (0x1040, 0x1048, 0x1050)))
    struct.pack_into("<I", data, 0x98+140, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1080, 0x109a, 0)
    for at, patch, keep in (
            (0, "", True), (0, "4883f903", False), (0, "4983f902", False),
            (4, "760b", False),  # Branch inside LEA.
            (0x48, "48ffc1 ebc3", True),  # Case 1 becomes case 2.
            (0x48, "4883c102 ebc2", False),  # Case 1 leaves the proven range.
            (0x48, "89ca ebcb", False),  # Clobber the base and jump to the load.
            (0x48, "e8b3ffffff c3", False),  # Enter the helper recursively.
            (0x50, "89442424 c3", True), (0x50, "89442428 c3", False)):
        case = data.copy()
        emit(case, at, patch)
        path.write_bytes(case)
        query = "origin 1091,mem32[rsp+32]"
        direct, via, _, warm = session(exe, path, query, "origin 1095,edx",
                                        "asm func:1000 32", query)
        assert direct == warm and text(direct) == (["u32(0x12345678)"] if keep else []), (patch, direct)
        assert [r["rva"] for r in via["lines"]] == ([0x1091, 0x1084] if keep else [0x1091]), via


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        for ext in (".dll", ".so"):
            path = Path(temp) / ("memory" + ext)
            exe = Path(sys.argv[1]).resolve()
            spills(exe, path)
            if ext == ".dll":
                call_spills(exe, path)
                guarded_footprints(exe, path)
                mixed_exits(exe, path)
                incoming_reads(exe, path)
            scheduled_values(exe, path)
            packed_reads(exe, path)
            scalar_calls(exe, path)
            callee_frames(exe, path)
            scalar_operands(exe, path)
            scalar_reads(exe, path)
            reuse(exe, path)
            updates(exe, path)
            epochs(exe, path)
            joins(exe, path)
            independent_inputs(exe, path)
            (elf_contracts if ext == ".so" else win_contracts)(exe, path)
    print("[PASS] stack definitions, byte overlap, input identity and dynamic frames")
