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
            field, body, warm = session(exe, path, "fields 1010", "decompile 1010 64", "fields 1010", compact=compact)
            assert text(field) == expected and field == warm, field
            assert "switch (" in str(body["lines"]) and "partial" not in body["scope"], body
    for target, prefix in ((0x1080, "c644242f00"),  # damaged input
                           (0x1021, ""),            # interior of an instruction
                           (0x2000, "")):           # invalid destination
        install(target, prefix)
        field, = session(exe, path, "fields 1010")
        assert not text(field) and ("partial" in field["scope"]) == (not prefix), field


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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        for ext in (".dll", ".so"):
            path = Path(temp) / ("memory" + ext)
            exe = Path(sys.argv[1]).resolve()
            spills(exe, path)
            if ext == ".dll":
                call_spills(exe, path)
                mixed_exits(exe, path)
            reuse(exe, path)
            updates(exe, path)
            epochs(exe, path)
            joins(exe, path)
            independent_inputs(exe, path)
            (elf_contracts if ext == ".so" else win_contracts)(exe, path)
    print("[PASS] stack definitions, byte overlap, input identity and dynamic frames")
