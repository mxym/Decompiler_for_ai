"""Use declared integer/pointer arguments at verified x64 stack offsets."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_callsite import run, text
from native_leaf_slots import check as check_leaf_slots
from native_leaf_swaps import check as check_leaf_swaps
from test_native_elf import image as elf_image
from test_native_export_loop import exported as exported_image
from test_native_object_transfers import Orders
from test_native_query import image, program


def check_entry_pointers(exe, root):
    """Dereferencing a physical input can identify fields without a prototype."""
    path = root / "physical_inputs.dll"
    pe = Orders()
    pure = pe.add("8d 41 01 c3")
    clobber = pe.add("4d 89 c2 c3")
    replace = pe.add("48 89 11 c3")
    damage = pe.add("48 89 11 c6 41 07 00 c3")
    fifth = "48 8b 44 24 28 "
    sixth = "48 8b 44 24 30 "
    p, q = "*[entry_rsp+0x28]", "*[entry_rsp+0x30]"
    read = "+0x4 read32"
    use = "8b 40 04 c3"
    cases = {}

    def case(code, *want, proof=0):
        at = pe.add(code, proof)
        cases[at] = list(want)
        return at

    case(fifth + use, p + read)
    case(sixth + use, q + read)
    case(fifth + "c3")  # Reading an address alone is not an object access.
    case(fifth + use, proof=None)
    child = case(fifth + "48 8b 40 10 48 8d 40 18 " + use,
                 p + "+0x10 read64 ptr", f"*({p}+0x10)+0x1c read32")
    case(fifth + "89 50 04 89 48 08 c3", p + "+0x4 write32; store arg2", p + "+0x8 write32; store arg1")
    case(fifth + "0f b7 40 04 c3", p + "+0x4 read16 zero-extended to 32")
    case(fifth + "f3 0f 58 40 04 c3", p + "+0x4 read32 f32 input to addss")
    case("48 8b 84 24 00 02 00 00 " + use, "*[entry_rsp+0x200]" + read)
    case("48 8b 84 24 08 02 00 00 " + use)
    choose = "85 c9 74 07 " + fifth + "eb 05 "
    case(choose + fifth + use, p + read)
    case(choose + sixth + use, f"one of {{{p}, {q}}}" + read)
    case(fifth + "48 89 44 24 30 " + sixth + use, p + read)
    case(fifth + "8b 40 04 ff c9 75 f4 c3", p + read)
    case(fifth + "8b 40 04 c6 44 24 2f 00 ff c9 75 ef c3")
    case("89 51 18 " + fifth + use, "arg1+0x18 write32; store arg2", p + read + " (if saved args intact)")
    case("89 51 18 c6 44 24 2f 00 " + fifth + use, "arg1+0x18 write32; store arg2")
    for code in ("c6 44 24 2f 00 " + fifth, "89 54 24 28 " + fifth,
                 "85 c9 74 05 c6 44 24 28 00 " + fifth, "48 8d 4c 24 28 " + fifth,
                 "41 89 12 " + fifth, "65 " + fifth, "67 " + fifth,
                 "8b 44 24 28 ", "48 8b 44 24 29 ", fifth + "b0 01 "):
        case(code + use)

    # The fixed frame moves slot 5 to [rsp+0x50]. Only a proved helper
    # store can change the identity of the object reloaded after a call.
    dst, src = "48 8d 4c 24 50 ", "48 8b 54 24 58 "
    for helper, setup, want in ((pure, "", [p + read]), (pure, "c6 44 24 57 00", []),
                                (replace, dst, ["arg2" + read]), (replace, src + dst, [q + read]),
                                (damage, src + dst, [])):
        ip, _ = pe.caller(setup, helper, "48 8b 44 24 50 8b 40 04")
        cases[ip] = want
    after = "48 8b 44 24 50 8b 40 04"
    ip, _ = pe.caller("48 89 cb", pure, "89 43 08 " + after)
    cases[ip] = ["arg1+0x8 write32", p + read + " (if saved args intact)"]
    ip, _ = pe.caller("49 89 ca", clobber, "41 89 42 08 " + after)
    cases[ip] = []
    pe.write(path)
    for mode in ("--session=full", "--session"):
        results = run(exe, path, [f"fields {ip:x} 20" for ip in cases], mode=mode)
        for (ip, expected), row in zip(cases.items(), results):
            assert [x["text"] for x in row["lines"]] == expected, (hex(ip), expected, row)
        body, a, b, asm, after = run(exe, path, [f"explain {child:x}", f"fields {child:x} 1", "next",
                                                "asm @1 1", f"explain {child:x}"], mode=mode)
        assert body == after and p not in text(body)
        assert [text(a), text(b)] == cases[child]
        assert b["lines"][0]["rva"] == asm["lines"][0]["rva"] == child+13
    typed, = run(exe, path, [f"fields {child:x}"], f"{child:x} u32 leaf(u32 k, u32 x, u32 y, u32 z, u64 n)\n")
    assert not typed["lines"], typed


def check_exported_inputs(exe, root):
    """Close a leaf's early exit before using untyped stack and home slots."""
    path = root/"leaf_inputs.dll"
    fifth = "48 8b 44 24 28 "
    p = "*[entry_rsp+0x28]"
    expected = p + "+0x4 read32"

    def write(body, tail="", writable=False):
        # A second export limits the first body, before a private helper.
        data = exported_image(bytes.fromhex(body), other=0x1040, writable=writable)
        data[0x240] = 0xc3
        helper = bytes.fromhex(tail)
        data[0x280:0x280+len(helper)] = helper
        path.write_bytes(data)

    for jump in ("75 74", "74 05 e9 6f 00 00 00", "0f 85 70 00 00 00"):
        early = fifth + "8b 48 04 85 d2 " + jump + " 89 c8 c3"
        write(early, "85 c9 74 02 ff c1 89 c8 c3")
        query, asm, again = run(exe, path, ["fields 1000", "asm func:1000", "fields 1000"])
        assert query == again and text(query) == expected, (jump, query, again)
        assert query["lines"][0]["rva"] == 0x1005 and "0x1080" in text(asm)
    # No stores, calls, stack changes, indirect transfers or edges back
    # into the caller are admitted by the separate exit check.
    for tail in ("48 89 11 c3", "e8 bb ff ff ff c3", "48 83 ec 08 48 83 c4 08 c3",
                 "ff e1", "e9 83 ff ff ff", "89 cb c3", "c2 08 00", "eb fe", "cc"):
        write(early, tail)
        row, = run(exe, path, ["fields 1000"])
        assert not row["lines"], (tail, row)
    write(early, "8d 41 01 c3", writable=True)
    assert not run(exe, path, ["fields 1000"])[0]["lines"]

    # Reverse their order. A previous helper must close before this export.
    body = bytes.fromhex(fifth+"8b 48 04 85 d2 0f 85 b0 ff ff ff 89 c8 c3")
    for helper, want in (("8d 41 01 c3", expected), ("e9 40 00 00 00", "")):
        data = exported_image(bytes.fromhex(helper), other=0x1040)
        data[0x240:0x240+len(body)] = body
        path.write_bytes(data)
        row, = run(exe, path, ["fields 1040"])
        assert text(row) == want, (helper, row)

    save, load = "48 89 4c 24 08 ", "48 8b 44 24 08 "
    store, read = "89 51 10 ", "8b 40 04 c3"
    put = "arg1+0x10 write32; store arg2"
    intact = " (if saved args intact)"
    cases = (
        (store+fifth+read, [put, expected+intact]),
        (save+store+load+read, [put, "arg1+0x4 read32"+intact]),
        (save+"85 d2 74 03 "+store+load+read, [put, "arg1+0x4 read32"+intact]),
        (save+load+"89 50 04 ff ca 75 f4 c3", ["arg1+0x4 write32"+intact]),
        (fifth+"89 50 04 ff ca 75 f4 c3", [p+"+0x4 write32"+intact]),
        (store+load+read, [put]),  # no preceding save
        (save+"85 d2 74 05 48 89 54 24 08 "+load+read, []),  # different inputs
        (store+"c6 44 24 2f 00 "+fifth+read, [put]),
        (save+store+"c6 44 24 0f 00 "+load+read, [put]),
        (save+store+"48 8d 4c 24 08 "+load+read, [put]),
        (save+store+"48 83 ec 08 48 83 c4 08 "+load+read, ["arg1+0x10 write32"]),
    )
    for body, want in cases:
        write(body)
        row, = run(exe, path, ["fields 1000"])
        assert [v["text"] for v in row["lines"]] == want, (body, want, row)
    write(save+store+load+read)
    for mode in ("--session=full", "--session"):
        before, head, next_page, after = run(
            exe, path, ["explain 1000", "fields 1000 1", "next", "explain 1000"], mode=mode)
        assert before == after and intact not in text(before)
        assert [text(head), text(next_page)] == cases[1][1], (head, next_page)


def check_pointer_fields(exe, root):
    """A declared pointer beyond the four register inputs can name its fields."""
    path = root / "stack_orders.dll"
    signature = "u32 key, Order* previous, u32 tax, u32 fee, Order* item, Order& other"
    layout = "Order+4 u32 units\nOrder+8 u32 code\n"
    fifth = "48 8b 44 24 28 "
    sixth = "48 8b 44 24 30 "
    use = "8b 40 04 "
    name = "item->units +0x4 read32"
    ref = "other.units +0x4 read32"
    replace = "48 8b 54 24 30 48 89 54 24 28 "
    branch = "85 c9 74 02 31 d2 "
    frame = "55 48 83 ec 30 48 8d 6c 24 30 "
    restore = "48 8b 45 30 "+use+"48 83 c4 30 5d c3"
    cases = [
        (fifth+use+"c3", [name]),
        (branch+fifth+use+"c3", [name]),
        (branch+sixth+use+"c3", [ref]),
        (fifth+"85 c9 48 0f 45 44 24 28 "+use+"c3", [name]),
        (fifth+"85 c9 48 0f 45 44 24 30 "+use+"c3", []),
        (fifth+"c6 44 24 2f 00 85 c9 48 0f 45 44 24 28 "+use+"c3", []),
        ("c6 44 24 2f 00 "+sixth+use+"c3", [ref]),
        ("c6 44 24 30 00 "+fifth+use+"c3", [name]),
        (frame+branch+restore, [name]),
        (frame+"c6 44 24 60 00 "+restore, []),  # same byte through RSP
        ("48 89 54 24 28 "+fifth+use+"c3", ["previous->units +0x4 read32"]),
        (replace+fifth+use+"c3", [ref]),
        (replace+"c6 44 24 2f 00 "+fifth+use+"c3", []),
        (replace+"89 4a 08 "+fifth+use+"c3", ["other.code +0x8 write32"]),
        ("85 c9 74 0a "+replace+fifth+use+"c3", []),
        (fifth+"89 48 04 "+sixth+use+"c3", ["item->units +0x4 write32"]),
        (fifth+use+"ff c9 75 f4 c3", [name]),
        (fifth+use+"c6 44 24 2f 00 ff c9 75 ef c3", []),
        ("48 83 ec 28 ff d0 48 8b 44 24 50 "+use+"48 83 c4 28 c3", []),
    ]
    for stop in ("c6 44 24 2f 00 ", "66 c7 44 24 27 00 00 ", "f3 0f 7f 44 24 20 ",
                 "85 c9 74 05 c6 44 24 28 00 ", "48 8d 4c 24 28 ", "41 89 12 ",
                 "48 83 e4 f0 ", "48 89 0c cc ", "65 ", "67 "):
        cases.append((stop+fifth+use+"c3", []))

    # The caller's fifth argument is at [rsp+0x58] inside these helpers.
    pure = "8d 41 01 c3"
    addr = "48 8b 54 24 58 48 8d 4c 24 50 "
    for helper, setup, wanted in (
            (pure, "", [name]),
            (pure, "48 8b 44 24 50 48 89 44 24 50 ", [name]),
            (pure, "48 8b 54 24 58 48 89 54 24 50 ", [ref]),
            ("89 44 24 58 c3", "", []),
            ("48 89 11 c3", addr, [ref]),
            ("48 89 11 c6 41 07 00 c3", addr, [])):
        lead = "48 83 ec 28 "+setup+"e8 "
        displacement = struct.pack("<i", -16-len(bytes.fromhex(lead))-4).hex()
        caller = bytes.fromhex(lead+displacement+" 48 8b 44 24 50 "+use+"48 83 c4 28 c3")
        data, (_, _, ip) = program([b"\xc3", bytes.fromhex(helper), caller])
        path.write_bytes(data)
        result, = run(exe, path, [f"fields {ip:x}"], layout+f"{ip:x} u32 after({signature})\n")
        assert [x["text"] for x in result["lines"]] == wanted, (helper, setup, result)

    data, addresses = program([b"\xc3"]+[bytes.fromhex(code) for code, _ in cases])
    path.write_bytes(data)
    addresses = addresses[1:]
    decl = layout+"".join(f"{ip:x} u32 get{i}({signature})\n" for i, ip in enumerate(addresses))
    answers = run(exe, path, [f"fields {ip:x}" for ip in addresses], decl)
    for (code, expected), row in zip(cases, answers):
        assert [x["text"] for x in row["lines"]] == expected, (code, row)
    ip = addresses[1]
    body, full, raw, query = run(exe, path, [f"explain {ip:x} 40", f"explain detail=full {ip:x} 40",
                                            f"asm func:{ip:x} 40", f"fields {ip:x}"], decl)
    assert all("item->units" in text(row) for row in (body, full, query)), (body, full, query)
    assert "item->units" not in text(raw) and query["lines"][0]["rva"] == ip+len(bytes.fromhex(branch+fifth))
    for unknown in ("", decl.replace("Order* item", "u64 amount")):
        assert not run(exe, path, [f"fields {ip:x}"], unknown)[0]["lines"]

    # Highest supported position, checking each side of the last byte.
    take = "48 8b 84 24 00 02 00 00 "+use+"c3"
    sig = ", ".join([f"u32 x{i}" for i in range(63)]+["Order* item"])
    for byte in (0x207, 0x208):
        body = bytes.fromhex("c6 84 24")+struct.pack("<i", byte)+bytes.fromhex("00 "+take)
        path.write_bytes(program([b"\xc3", body])[0])
        row, = run(exe, path, ["fields 1010"], layout+f"1010 u32 last({sig})\n")
        assert [v["text"] for v in row["lines"]] == ([name] if byte == 0x208 else []), row

    # An exported, stack-neutral leaf may legitimately have no unwind
    # entry. A typed address alone does not establish this boundary.
    for exported, adjust in ((True, False), (False, False), (True, True)):
        data = image()
        if exported:
            struct.pack_into("<II", data, 0x98+112, 0x2000, 0x80)
            struct.pack_into("<5I", data, 0x400+20, 1, 1, 0x2030, 0x2034, 0x2038)
            struct.pack_into("<IIH", data, 0x430, 0x1020, 0x2040, 0)
            struct.pack_into("16s", data, 0x440, b"leaf")
        body = bytes.fromhex("53 48 8b 44 24 30 "+use+"5b c3" if adjust else branch+fifth+use+"c3")
        data[0x220:0x220+len(body)] = body
        path.write_bytes(data)
        row, = run(exe, path, ["fields 1020"], layout+f"1020 u32 leaf({signature})\n")
        assert [x["text"] for x in row["lines"]] == ([name] if exported and not adjust else []), row
        raw, = run(exe, path, ["fields 1020"])
        assert text(raw) == ("*[entry_rsp+0x28]+0x4 read32" if exported and not adjust else ""), raw


def check(exe, root):
    path = root/"invoice.dll"
    decl = "1000 u32 settle(u32 id, u32 qty, u32 fee, u32 tax, u32 amount, Order* item)\n"

    def pe(code, signature=decl):
        path.write_bytes(program([bytes.fromhex(code)])[0])
        return tuple(map(text, run(exe, path, ["explain 1000 50", "explain detail=full 1000 50",
                                               "asm func:1000 50"], signature)))

    def framed(body):
        return "48 83 ec 28 " + body + " 48 83 c4 28 c3"

    read = framed("8b 44 24 50")
    small, full, raw = pe(read)
    assert "eax=amount" in small and "eax = amount;" in full and "rsp" in raw, (small, full, raw)
    assert "[rsp+80]" in pe(read, "")[0]
    assert "[rsp+80]" in pe(read, decl.replace("u32 amount", "u64 amount"))[0]
    assert "[rsp+80]" in pe(framed("0f b6 44 24 50"))[0]
    narrow = pe(framed("0f be 44 24 50"), decl.replace("u32 amount", "i8 amount"))[0]
    assert "i8(amount)" in narrow, narrow
    # The sixth argument is still a pointer-width address. C++ references
    # name the referenced object, so loading their slot takes its address.
    addr = decl.replace("u32 settle", "Order* settle")
    assert "rax=item" in pe(framed("48 8b 44 24 58"), addr)[0]
    assert "(&item)" in pe(framed("48 8b 44 24 58"), addr.replace("Order* item", "Order& item"))[0]

    # Count pushed registers, the Win64 home area, and signed ADD -128.
    code = "53 48 83 ec 20 8b 44 24 50 48 8b 54 24 58 48 83 c4 20 5b c3"
    small, full, raw = pe(code)
    assert "eax=amount" in small and "rdx=item" in small and "eax = amount;" in full
    assert "amount" not in raw and "item" not in raw
    row, asm = run(exe, path, ["explain 1000 1 2", "asm @1 1"], decl)
    assert text(row) == "eax=amount" and row["lines"][0]["rva"] == asm["lines"][0]["rva"] == 0x1005
    assert "amount" in pe("48 83 c4 80 8b 84 24 a8 00 00 00 48 81 c4 80 00 00 00 c3")[0]
    # A store to the outgoing area is below the first input and must
    # remain in the body. The input name survives any grouping of MOVs.
    out = pe("48 83 ec 28 48 8b 44 24 58 48 89 44 24 20 31 c0 48 83 c4 28 c3")[0]
    assert "item" in out and "[rsp+32]" in out, out
    branch = pe(framed("83 7c 24 50 00 74 02 8b c1"))[0]
    assert "amount" in branch, branch
    read = "8b 44 24 28 89 42 08 c3"
    for bad in ("89 4c 24 28 " + read,     # overwrite
                "66 89 4c 24 27 " + read,  # partial overlap
                "48 8d 54 24 28 " + read,  # address escapes
                "48 89 e2 " + read,        # alias of RSP
                "85 c9 74 01 90 " + read,  # alternate predecessor
                "ff d2 " + read,           # unknown call
                "48 83 e4 f0 " + read,     # stack realignment
                "67 " + read,              # 32-bit address
                "8b 44 24 20 c3",          # fourth home slot
                "8b 44 24 29 c3",          # wrong byte position
                "8b 44 14 28 c3"):         # indexed address
        result = pe(bad)[0]
        assert "amount" not in result, (bad, result)

    # SysV uses six integer registers, without a four-slot home area.
    target = root/"invoice.so"
    unix = "add_tax u32 settle(u32 a, u32 b, u32 c, u32 d, u32 e, u32 f, u32 amount, u32 qty)\n"
    for code in ("53 8b 44 24 10 5b c3", "53 8b 44 24 18 5b c3"):
        data = elf_image()
        body = bytes.fromhex(code)
        data[0x220:0x220+len(body)] = body
        for offset in (0x440, 0x540):
            struct.pack_into("<Q", data, offset, len(body))
        target.write_bytes(data)
        result = text(run(exe, target, ["explain add_tax 30"], unix)[0])
        expected = "qty" if "24 18" in code else "amount"
        assert expected in result and "[rsp" not in result, result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_entry_pointers(Path(sys.argv[1]).resolve(), Path(tmp))
        check_exported_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_pointer_fields(Path(sys.argv[1]).resolve(), Path(tmp))
        check_leaf_slots(Path(sys.argv[1]).resolve(), Path(tmp))
        check_leaf_swaps(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Win64 and SysV typed stack inputs")
