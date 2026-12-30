"""Private scalar slots in small x64 billing functions; static fixtures only."""
import ast
from ctypes import c_int32
import struct

from test_native_callsite import run, text
from test_native_elf import image as elf_image
from test_native_query import eval_u32, program


def check_unused_stack_read(exe, root):
    # First m32 [entry RSP+40] is an observation, even though LEA kills EAX.
    # The ADD reads the same slot again and only its value reaches RET.
    initial = bytes.fromhex("8b 44 24 28")
    body = bytes.fromhex("31 d1 45 31 c8 41 8d 04 08 03 44 24 28 c3")
    path = root/"incoming_stack_read.dll"
    decl = "1010 u32 blend5(u32 a, u32 b, u32 c, u32 d, u32 tail)\n"
    marked = "v1 = mem32[entry_rsp + 40]"
    result = "return u32((c ^ d) + (a ^ b) + tail)"

    def pe(code, signature=decl, commands=("explain 1010",)):
        data, ips = program([b"\xc3", code])
        assert ips == [0x1000, 0x1010]
        path.write_bytes(data)
        return run(exe, path, commands, signature)

    # Keep the original cast of a signed input when that read is returned.
    signed = decl.replace("u32 tail", "i32 tail")
    assert text(pe(initial+b"\xc3", signed)[0]) == "return u32(tail)"
    twice = initial*2+b"\xc3"
    direct = text(pe(twice, signed)[0]).splitlines()
    assert direct[-1] == "return u32(tail)", direct
    assert text(pe(body)[0]) == result
    for label in ("a,", "tail)"):
        signature = decl.replace(label, "entry_rsp"+label[-1])
        named = text(pe(initial+body, signature)[0])
        assert "entry_rsp" in named and "mem32[entry_rsp +" not in named, named
    # A native subsystem or the image loader entry is not an ordinary function.
    # Removing .pdata also leaves no independently known entry for the declaration.
    for fmt, field, value in (("<H", 68, 1), ("<I", 16, 0x1010), ("<Q", 136, 0)):
        data = program([b"\xc3", initial+body])[0]
        struct.pack_into(fmt, data, 0x98+field, value)
        path.write_bytes(data)
        assert "mem32[entry_rsp +" not in text(run(exe, path, ["explain 1010"], decl)[0])

    for code, signature in (
            (initial+body, ""),
            (initial+body, decl.replace("u32 tail", "u64 tail")),
            (initial+body.replace(b"\x28", b"\x30"), decl.replace("tail)", "tail, u32 next)")),
            (initial.replace(b"\x28", b"\x20")+body.replace(b"\x28", b"\x20"), decl),
            (bytes.fromhex("48 83 ec 08")+initial.replace(b"\x28", b"\x30")+
                body[:-1].replace(b"\x28", b"\x30")+bytes.fromhex("48 83 c4 08 c3"), decl),
            (initial+bytes.fromhex("4c 8d 14 24")+body[:-5]+bytes.fromhex("41 03 42 28 c3"), decl),
            (initial+bytes.fromhex("01 c1")+body, decl)):
        assert "mem32[entry_rsp +" not in text(pe(code, signature)[0]), (code.hex(), signature)

    # The same two MOVs fit before the next ELF symbol at +1030.
    # SysV RSP+40 is the eleventh integer input, not Win64's fifth.
    elf_path = root/"incoming_stack_read.so"
    elf = elf_image()
    elf[0x220:0x220+len(twice)] = twice
    for offset in (0x440, 0x540):
        struct.pack_into("<Q", elf, offset, len(twice))
    elf_path.write_bytes(elf)
    sig = "add_tax u32 existing(" + ", ".join(f"u32 x{i}" for i in range(10)) + ", i32 tail)\n"
    other, asm = run(exe, elf_path, ["explain add_tax", "asm func:add_tax 8"], sig)
    assert "mem32[entry_rsp +" not in text(other), other
    assert [(r["rva"], r["text"]) for r in asm["lines"]] == [
        (0x1020, "mov eax, [rsp+0x28]"), (0x1024, "mov eax, [rsp+0x28]"), (0x1028, "ret")], asm

    ordinary, raw, full = pe(initial+body, commands=(
        "explain 1010", "asm func:1010 16", "explain detail=full 1010"))
    assert text(ordinary).splitlines()[-1] == result, ordinary
    assert text(ordinary).splitlines() == [marked, result] and not ordinary["limited"], ordinary
    assert text(full).splitlines() == [marked+";", result+";"] and not full["limited"], full
    assert [row["rva"] for row in raw["lines"]] == [0x1010, 0x1014, 0x1016, 0x1019, 0x101d, 0x1021], raw
    first, first_asm, second, second_asm = pe(initial+body, commands=(
        "explain 1010 1", "asm @1 1", "explain 1010 1 1", "asm @1 1"))
    assert first["limited"] and not second["limited"], (first, second)
    for evidence, asm, row, statement, access in (
            (first, first_asm, 0, marked, "mov eax, [rsp+0x28]"),
            (second, second_asm, 4, result, "add eax, [rsp+0x28]")):
        assert text(evidence) == statement, evidence
        assert raw["lines"][row] == asm["lines"][0] == {"rva": evidence["lines"][0]["rva"], "text": access}

    assert direct == [marked, "return u32(tail)"], direct
    sixth = (initial+body).replace(b"\x28", b"\x30")
    six = decl.replace("tail)", "tail, u32 extra)")
    assert text(pe(sixth, six)[0]).splitlines() == [marked.replace("40", "48"), result.replace("tail", "extra")]
    assert text(pe(initial+body, decl.replace("tail", "v1"))[0]).splitlines() == [
        marked.replace("v1", "v2"), result.replace("tail", "v1")]


def check_fixed_stack_events(exe, root):
    # No Project, no debug. The two m32 accesses are independent observations.
    # The 64-bit ADD and LEA restore RCX before the second load, and the last
    # ADD overwrites those flags. Either form returns the second value + ECX.
    path = root/"fixed_stack_events.dll"
    physical = "mem32[rsp + 40]"
    cases = (
        ("8b442428 4883c107 488d49f9 8b442428 01c8 c3", 12, "eax"),
        ("448b542428 448b542428 4489d0 01c8 c3", 5, "r10d"),
    )
    for code, delta, reg in cases:
        fixture, entries = program([b"\xc3", bytes.fromhex(code)])
        assert entries == [0x1000, 0x1010]
        path.write_bytes(fixture)
        ordinary, raw, one, asm1, two, asm2 = run(exe, path, (
            "explain 1010", "asm func:1010 16",
            "explain 1010 1", "asm @1 1", "explain 1010 1 1", "asm @1 1"))
        first, last = text(ordinary).splitlines()
        assert first == "v1 = "+physical and last.startswith("return "), ordinary
        assert last.count(physical) == 1 and not ordinary["limited"], ordinary
        for old_input in (0, 7, 0xffffffff, 0x7766554480000000):
            for loaded in (0, 1, 0x80000000, 0xffffffff):
                expr = ast.parse(last[7:].replace(physical, str(loaded)), mode="eval").body
                assert eval_u32(expr, old_input) == ((old_input+loaded)&0xffffffff), last
        assert one["limited"] and not two["limited"], (one, two)
        assert text(one) == first and text(two) == last, (one, two)
        reads = [r for r in raw["lines"] if r["text"] == f"mov {reg}, [rsp+0x28]"]
        assert [r["rva"] for r in reads] == [0x1010, 0x1010+delta], raw
        for pg, asm, read in zip((one,two),(asm1,asm2),reads):
            assert pg["lines"][0]["rva"] == read["rva"] and asm["lines"] == [read], (pg, asm)

    # A decoded NOP has no address/data effects, even with a memory-shaped
    # operand using RAX (the register holding the first read).
    initial = bytes.fromhex("8b442428")
    tail = bytes.fromhex("31d1 4531c8 418d0408 03442428 c3")
    expected = None
    import json
    import subprocess
    for padding in ("", "90", "9090", "6690", "0f1f00", "6790", "670f1f00", "670f1f440000"):
        fixture, _ = program([b"\xc3", initial+bytes.fromhex(padding)+tail])
        path.write_bytes(fixture)
        ordinary, raw = run(exe, path, ("explain 1010", "asm func:1010 16"))
        rendered = text(ordinary).splitlines()
        assert rendered[0] == "v1 = "+physical and len(rendered) == 2, ordinary
        assert not ordinary["limited"] and rendered[-1].count(physical) == 1, ordinary
        if expected is None:
            expected = rendered
        assert rendered == expected, (padding, ordinary)
        compact = json.loads(subprocess.check_output(
            [exe, path, "--json=v1", "--session", "--gpu=off"], input=b"explain 1010\n"))
        assert text(compact).replace(" ", "") == text(ordinary).replace(" ", ""), compact
        reads = [r["rva"] for r in raw["lines"] if "[rsp+0x28]" in r["text"]]
        assert reads == [0x1010, 0x101d+len(bytes.fromhex(padding))], raw

        decl = "1010 u32 blend5(u32 a, u32 b, u32 c, u32 d, i32 tail)\n"
        declared = run(exe, path, ("explain 1010",), decl)[0]
        project = path.with_suffix(".dfa")
        declared_compact = json.loads(subprocess.check_output(
            [exe, path, "--json=v1", "--session", "--gpu=off", "--project="+str(project)],
            input=b"explain 1010\n"))
        project.unlink()
        for named in (declared, declared_compact):
            body = text(named).replace(" ", "")
            assert not named["limited"] and "mem32[entry_rsp+40]" in body and "tail" in body, named

    # Partial read/modify/write changes subsequent RCX low bits and consumes
    # the old stack value through AL. Both memory writes below are observable.
    # The raw fixture independently fixes the PCs; the rendered check allows
    # a genuine local binding, provided the inserted effect still appears.
    for intervening, effect in (
            ("00 c1", ("cl+=al", "addcl,al", "u8(arg1+arg5)", "u8(a+tail)")),
            ("89 44 24 28", ("[rsp+40]=", "mov[rsp+40],")),
            ("89 01", ("[rcx]=", "mov[rcx],"))):
        code = initial+bytes.fromhex("6690 "+intervening)+tail
        fixture, _ = program([b"\xc3", code])
        path.write_bytes(fixture)
        ordinary, raw = run(exe, path, ("explain 1010 24", "asm func:1010 16"))
        compact = json.loads(subprocess.check_output(
            [exe, path, "--json=v1", "--session", "--gpu=off"], input=b"explain 1010 24\n"))
        assert raw["lines"][2]["rva"] == 0x1016, raw
        assert raw["lines"][0]["text"] == "mov eax, [rsp+0x28]", raw
        assert raw["lines"][-2]["text"] == "add eax, [rsp+0x28]", raw
        for answer in (ordinary, compact):
            rendered = text(answer).replace(" ", "").replace("0x28", "40")
            assert not answer["limited"] and any(e in rendered for e in effect), answer

    fixture, _ = program([b"\xc3", bytes.fromhex("8b442428 6690 8b442428 03442430 c3")])
    path.write_bytes(fixture)
    ordinary, raw = run(exe, path, ("explain 1010 24", "asm func:1010 16"))
    compact = json.loads(subprocess.check_output(
        [exe, path, "--json=v1", "--session", "--gpu=off"], input=b"explain 1010 24\n"))
    assert [r["rva"] for r in raw["lines"] if "[rsp+" in r["text"]] == [0x1010, 0x1016, 0x101a], raw
    for answer in (ordinary, compact):
        shown = text(answer).replace(" ", "").replace("0x28", "40").replace("0x30", "48")
        assert not answer["limited"] and shown.count("[rsp+40]") == 2 and "[rsp+48]" in shown, answer

    # An addr32 operand really does access memory; the same prefix
    # on a decoded NOP does not. Also retain the conditional m32 store.
    for effect, raw_prefix, displayed in (
            ("67 8b 4c 24 28", "mov ecx, [esp+0x28]", ("ecx=[u32(esp+40)]", "movecx,[esp+40]")),
            ("67 89 44 24 28", "mov [esp+0x28], eax", ("[u32(esp+40)]=eax", "mov[esp+40],eax")),
            ("85 d2 74 04 89 44 24 28", "test edx, edx", ("[rsp+40]=eax", "mov[rsp+40],eax"))):
        fixture, _ = program([b"\xc3", initial + bytes.fromhex("6790 "+effect) + tail])
        path.write_bytes(fixture)
        for mode in ("--session=full", "--session"):
            answer, raw = map(json.loads, subprocess.check_output(
                [exe, path, "--json=v1", mode, "--gpu=off"],
                input=b"explain 1010 40\nasm func:1010 24\n").splitlines())
            assert raw["lines"][2]["rva"] == 0x1016 and raw["lines"][2]["text"] == raw_prefix, raw
            assert raw["lines"][0]["text"] == "mov eax, [rsp+0x28]", raw
            assert raw["lines"][-2]["text"] == "add eax, [rsp+0x28]", raw
            shown = text(answer).replace(" ", "").replace("0x28", "40")
            assert not answer["limited"] and any(effect in shown for effect in displayed), answer

    # ADD reads the old EAX, unlike the NOP's memory-shaped operand.
    fixture, _ = program([b"\xc3", initial+bytes.fromhex("01c1")+tail])
    path.write_bytes(fixture)
    ordinary, raw = run(exe, path, ("explain 1010", "asm func:1010 16"))
    assert "v1 = "+physical not in text(ordinary), ordinary
    assert [r["rva"] for r in raw["lines"] if "[rsp+0x28]" in r["text"]] == [0x1010, 0x101f], raw

    # The exact two-read proof has already seen the second read when this
    # third memory event invalidates it. Do not publish the provisional shape
    # or lose any physical read in the instruction-backed first answer.
    fixture, _ = program([b"\xc3", bytes.fromhex("8b442428 8b442428 03442430 c3")])
    path.write_bytes(fixture)
    ordinary, raw = run(exe, path, ("explain 1010", "asm func:1010 16"))
    shown = text(ordinary).replace(" ", "").replace("0x28", "40").replace("0x30", "48")
    assert not ordinary["limited"] and "v1=" not in shown, ordinary
    assert shown.count("[rsp+40]") == 2 and shown.count("[rsp+48]") == 1, ordinary
    assert [(r["rva"],r["text"]) for r in raw["lines"]] == [
        (0x1010, "mov eax, [rsp+0x28]"), (0x1014, "mov eax, [rsp+0x28]"),
        (0x1018, "add eax, [rsp+0x30]"), (0x101c, "ret")], raw

    # The existing explicit declaration also retains its old sign cast after
    # an intervening instruction. This is separate from the untyped proof.
    code = bytes.fromhex("8b442428 90 8b442428 c3")
    fixture, _ = program([b"\xc3", code])
    path.write_bytes(fixture)
    decl = "1010 u32 quote(u32 a, u32 b, u32 c, u32 d, i32 tail)\n"
    ordinary, raw = run(exe, path, ("explain 1010", "asm func:1010 16"), decl)
    assert text(ordinary).splitlines() == ["v1 = mem32[entry_rsp + 40]", "return u32(tail)"], ordinary
    assert [(r["rva"],r["text"]) for r in raw["lines"]] == [
        (0x1010, "mov eax, [rsp+0x28]"), (0x1014, "nop"),
        (0x1015, "mov eax, [rsp+0x28]"), (0x1019, "ret")], raw


def check(exe, root):
    check_unused_stack_read(exe, root)
    check_fixed_stack_events(exe, root)
    check_spilled_read(exe, root)
    path = root/"leaf.dll"
    decl = "1010 u32 price(u32 nItems, u32 unitCost, u32 tax)\n"
    # Win64: RBP at the top of a fixed 16-byte allocation, not entry RSP.
    start = "55 48 83 ec 10 48 8d 6c 24 10 "
    end = " 48 83 c4 10 5d c3"

    def pe(body, signature=decl, prefix=start, tail=end):
        data, ips = program([b"\xc3", bytes.fromhex(prefix + body + tail)])
        assert ips == [0x1000, 0x1010]
        path.write_bytes(data)
        return text(run(exe, path, ["explain 1010 80"], signature)[0])

    # subtotal = nItems * unitCost; fee = subtotal > 1800 ? tax + 4 : tax ^ 8
    # The arms overwrite EAX but both define the same new 32-bit local.
    band = ("89 4d fc 89 55 f8 8b 45 fc 0f af 45 f8 89 45 f4 "
            "81 7d f4 08 07 00 00 76 0b "
            "44 89 c0 83 c0 04 89 45 f0 eb 09 "
            "44 89 c0 83 f0 08 89 45 f0 "
            "8b 45 f4 03 45 f0 6b c0 03")
    expected = ["local1 = u32(nItems * unitCost)",
                "local2 = local1 > 0x708 ? u32(tax + 4) : u32(tax ^ 8)",
                "return u32((local1 + local2) * 3)"]
    assert pe(band).splitlines() == expected
    full, raw, row, anchor, next_row, branch = run(
        exe, path, ["explain detail=full 1010 80", "asm func:1010 80",
                    "explain 1010 1", "asm @1 1", "explain 1010 1 1", "asm @1 1"], decl)
    assert text(full).splitlines() == [s+";" for s in expected]
    assert "rbp" in text(raw) and not any(s in text(raw) for s in ("local1", "nItems"))
    for part, asm, i, mnemonic in ((row, anchor, 0, "mov"), (next_row, branch, 1, "jbe")):
        assert part["limited"] and text(part) == expected[i]
        assert part["lines"][0]["rva"] == asm["lines"][0]["rva"]
        assert text(asm).startswith(mnemonic), asm

    signed = pe(band.replace("76 0b", "7e 0b"))
    assert signed == "\n".join(expected).replace("local1 > 0x708", "i32(local1) > i32(0x708)")
    # Same low bits, different signed comparison after the product wraps.
    for value, outcomes in ((1800, (False, False)), (1801, (True, True)),
                            (0x80000000, (True, False)), (0xffffffff, (True, False))):
        assert (value > 1800, c_int32(value).value > 1800) == outcomes

    for width, spill, sx, zx in ((8, "88 4d fe ", "be", "b6"), (16, "66 89 4d fe ", "bf", "b7")):
        sig = f"1010 u32 adjust(i{width} delta)\n"
        assert pe(spill+"0f "+sx+" 45 fe", sig) == f"return u32(i{width}(delta))"
        assert pe(spill+"0f "+zx+" 45 fe", sig) == f"return u{width}(delta)"

    # A signed character -1 returned through MOVZX is 255 at wider
    # widths, not -1. Reading AL itself observes no extension.
    for src, load, signed in ((8, "0f b6 01", "0f be 01"), (16, "0f b7 01", "0f bf 01")):
        decl_zx = f"1010 i32 unpack(Word* w)\nWord+0 i{src} letter\n"
        result = f"u{src}(w->letter)"
        assert pe(load, decl_zx, "", " c3") == "return "+result
        brief, full, fields, asm = run(exe, path, ["explain 1010", "explain detail=full 1010",
                                                  "fields 1010", "asm @1 2"], decl_zx)
        assert text(brief) == "return "+result and f"return {result};" in text(full)
        assert text(fields) == f"w->letter +0x0 read{src}"
        assert fields["lines"][0]["rva"] == asm["lines"][0]["rva"] == 0x1010
        assert text(asm).startswith("movzx eax, ") and text(asm).endswith("ret")
        assert pe("48 "+load, decl_zx.replace("i32", "u64"), "", " c3") == f"return u64({result})"
        assert pe(load, decl_zx.replace("i32", f"i{src}"), "", " c3") == "return w->letter"
        assert pe(load, decl_zx.replace(f"i{src} letter", f"u{src} letter"), "", " c3") == "return w->letter"
        assert pe(load, decl_zx.replace(f"i{src} letter", "i32 letter"), "", " c3") == f"return mem{src}[w]"
        assert pe(signed, decl_zx, "", " c3") == f"return u32(i{src}(w->letter))"
        assert pe(load+" b8 2a 00 00 00", decl_zx, "", " c3").endswith("\nreturn 42")
        if src == 16:
            assert pe(load, decl_zx.replace("i32", "i8"), "", " c3") == "return u8(w->letter)"

    # A one-byte lexical difference is not a difference of signed chars.
    # FF vs 01 gives EAX=254; masked after sign-extension it gives FFFFFFFE.
    pair = "1010 i32 rank(A* lhs, B* rhs)\nA+4 i8 lead\nB+5 i8 key\n"
    delta = "0f b6 41 04 0f b6 4a 05 29 c8"
    fixed = "return u32(u8(lhs->lead) - u8(rhs->key))"
    assert pe(delta, pair, "", " c3") == fixed
    full, reads, left, _, right = run(exe, path, ["explain detail=full 1010", "fields 1010", "asm @1 1",
                                                  "fields 1010", "asm @2 1"], pair)
    assert fixed+";" in text(full)
    assert [r["rva"] for r in reads["lines"]] == [0x1010, 0x1014]
    assert text(reads).splitlines() == ["lhs->lead +0x4 read8", "rhs->key +0x5 read8"]
    assert text(left).startswith("movzx eax, ") and text(right).startswith("movzx ecx, ")
    # The second read can consume RDX and define EDX in the same instruction.
    assert pe(delta.replace("4a", "52").replace("c8", "d0"), pair, "55 48 89 e5 ", " 5d c3") == fixed
    assert pe(delta, pair.replace("i8", "u8"), "", " c3") == "return u32(lhs->lead - rhs->key)"
    assert pe(delta, pair.replace("i8 key", "u8 key"), "", " c3") == "return u32(u8(lhs->lead) - rhs->key)"
    # Reverse the two arguments, not the machine subtraction. RDX
    # supplies the minuend; RCX is read before ECX overwrites it.
    reverse_delta = "0f b6 42 05 0f b6 49 04 29 c8"
    reverse_form = "return u32(u8(rhs->key) - u8(lhs->lead))"
    assert pe(reverse_delta, pair, "", " c3") == reverse_form
    full, reads, left, _, right = run(exe, path, ["explain detail=full 1010", "fields 1010", "asm @1 1",
                                                  "fields 1010", "asm @2 1"], pair)
    assert reverse_form+";" in text(full)
    assert text(reads).splitlines() == ["rhs->key +0x5 read8", "lhs->lead +0x4 read8"]
    assert [r["rva"] for r in reads["lines"]] == [0x1010, 0x1014]
    assert text(left).startswith("movzx eax, ") and text(right).startswith("movzx ecx, ")
    assert pe(reverse_delta, pair.replace("i8 lead", "u8 lead"), "", " c3") == (
        "return u32(u8(rhs->key) - lhs->lead)")
    for bad in (reverse_delta.replace("49 04", "4a 05"),   # two reads from RDX
                reverse_delta.replace("42 05", "43 05"),   # not an entry pointer
                reverse_delta.replace("29 c8", "29 d0")):  # other subtrahend
        assert reverse_form not in pe(bad, pair, "", " c3")
    for sig in (pair.replace("i8 lead", "i16 lead"), pair.replace("i8 key", "i32 key")):
        assert "u8(lhs->lead)" not in pe(reverse_delta, sig, "", " c3")
        assert "u8(rhs->key)" not in pe(reverse_delta, sig, "", " c3")
    # Do not recast just one input on incomplete evidence.
    for sig in ("", pair.replace("i8 key", "i16 key"), pair.replace("i8 lead", "i32 lead"),
                pair.replace("i32", "u16"), pair.replace("i32", "u64"), pair.replace("lhs", "u8")):
        out = pe(delta, sig, "", " c3")
        assert "u8(lhs->lead)" not in out and "u8(rhs->key)" not in out
    for other in (delta.replace("4a 05", "49 04"),    # two reads of the same member
                  delta.replace("b6 4a", "be 4a"),    # MOVSX
                  delta.replace("0f b6 4a", "8a 4a"), # only CL written
                  delta.replace("29 c8", "28 c8"),    # only AL observed by SUB
                  "48 89 ca "+delta):                 # second input redefined
        assert "u8(lhs->lead)" not in pe(other, pair, "", " c3")
    flags = pe(delta+" 0f 92 c0", pair, "", " c3")
    assert "setb al" in flags and fixed not in flags

    # Both arms read the same byte. A NOP on one arm or a shared RET
    # must not manufacture a dependency on alt through a one-sided cast.
    letter = "1010 i32 unit(Word* w, i32 alt)\nWord+0 i8 letter\n"
    for arms in ("85 d2 74 04 0f b6 01 c3 0f b6 01 90", "85 d2 74 05 0f b6 01 eb 03 0f b6 01"):
        out = pe(arms, letter, "", " c3")
        assert "w->letter" in out and "alt" not in out and "?" not in out
    assert pe("0f b6 01", letter, "55 48 89 e5 ", " 5d c3") == "return u8(w->letter)"
    assert pe("0f b6 01", letter, "", " c3 90") == "return w->letter"  # incomplete extent


    # A signed duration field interpreted as unsigned seconds, then
    # scaled to milliseconds: -1 encodes 65535 seconds, not -1.
    watch = "1010 i32 total(Timer* t)\nTimer+4 i16 ticks\n"
    word_read, imm = "0f b7 41 04 ", "69 c0 e8 03 00 00"
    scale = word_read + imm
    assert pe(scale, watch, "", " c3") == "return u16(t->ticks) * 0x3e8"
    assert pe(word_read+"48 "+imm, watch.replace("i32", "i64"), "", " c3") == \
        "return u64(u16(t->ticks)) * 0x3e8"
    assert pe(word_read+"6b c0 3c", watch, "", " c3") == "return u16(t->ticks) * 60"
    assert pe(scale, watch.replace("i16", "u16"), "", " c3") == "return t->ticks * 0x3e8"
    assert pe(scale, watch.replace("i16", "i32"), "", " c3") == "return mem16[t + 4] * 0x3e8"
    assert "i16(t->ticks)" in pe(scale.replace("b7", "bf"), watch, "", " c3")
    # Positive scale, product representable for every word, exact
    # accumulator width and no additional instructions in the body.
    assert "u16(t->ticks)" in pe(word_read+"69 c0 00 80 00 00", watch, "", " c3")
    for other in ("69 c0 01 80 00 00", "6b c0 ff", "0f af c2", imm+" 90"):
        assert "u16(t->ticks)" not in pe(word_read+other, watch, "", " c3")
    assert pe(scale+" 31 c0", watch, "", " c3").splitlines()[-1] == "return 0"
    assert "u16(t->ticks)" not in pe(scale, watch.replace("i32", "i64"), "", " c3")

    # Negative differences: CWDE stops at EAX, CDQE propagates through
    # RAX. For a low word of 0xffff that is 0xffffffff vs 0xffffffffffffffff.
    byte = "88 4d f8 8a 45 f8 "
    word = "66 89 4d f8 66 8b 45 f8 "
    dword = "89 4d f8 8b 45 f8 "
    wide = "1010 u64 adjust(u16 delta)\n"
    assert pe(byte+"66 98", "1010 u16 adjust(u8 delta)\n") == "return u16(i8(delta))"
    assert pe(word+"98", wide) == "return u64(u32(i16(delta)))"
    assert pe(word+"98 48 98", wide) == "return u64(i32(u32(i16(delta))))"
    assert pe(dword+"48 98", wide.replace("u16", "u32")) == "return u64(i32(delta))"
    # A prior low write cannot establish the rest of AX/EAX. Even with
    # a full EAX input, CBW alone cannot justify replacing the whole result.
    for bad in (byte+"98", word+"48 98", byte+"66 98 48 98", dword+"66 98",
                dword+"66 99", dword+"99", dword+"48 99"):
        assert "[rbp" in pe(bad)

    # The unsigned operation is on the input bits, not just the result.
    # For ticks=-1, SHR yields 2**63-1 while SAR keeps all 64 bits set.
    def shift(code, sig):
        return pe(code, sig, "", " c3")

    ticks = "1010 u64 half(i64 ticks)\n"
    half = "48 89 c8 48 d1 e8"
    assert shift(half, ticks) == "return (u64(ticks) >> 1)"
    assert shift(half, ticks.replace("i64", "u64")) == "return (ticks >> 1)"
    assert shift(half, "1010 u64 half()\n") == "return (arg1 >> 1)"
    assert shift(half, ticks.replace("i64", "i16")) == "return (ticks >> 1)"
    assert shift("48 89 c8 48 d1 f8", ticks) == "return u64(i64(ticks) >> 1)"
    assert shift("48 89 c8 48 c1 e0 3f", ticks) == "return u64(u64(ticks) << 63)"
    assert shift("48 89 c8 48 c1 e8 41", ticks) == "return (u64(ticks) >> 1)"
    variable = "1010 u64 total(i64 n, i64 x)\n"
    assert shift("48 89 d0 48 d3 e8", variable) == "return (u64(x) >> (u8(n) & 63))"
    assert pe("48 89 4d f8 48 c1 6d f8 09 48 8b 45 f8", ticks).splitlines() == [
        "local1 = (u64(ticks) >> 9)", "return local1"]
    fifth = "1010 u64 total(u64 a, u64 b, u64 c, u64 d, i64 ticks)\n"
    assert shift("55 48 89 e5 48 8b 45 30 48 c1 e8 21 5d", fifth).splitlines() == [
        "local1 = ticks", "return (u64(local1) >> 33)"]

    # A negative dword from a named field is zero-extended by EAX before
    # RAX shifts. MOVSXD has a different bit pattern; MOV AL lacks high bits.
    meter = "1010 u64 band(Meter* a)\n"
    field = meter+"Meter+0 i32 units\n"
    assert shift("8b 01 48 c1 e8 0c", field) == "return (u64(u32(a->units)) >> 12)"
    assert shift("8b 01 48 c1 e8 0c", meter) == "return (u64(mem32[a]) >> 12)"
    assert shift("8b 01 c1 e8 21", field) == "return (u32(a->units) >> 1)"
    assert shift("48 63 01 48 d1 e8", field) == "return (u64(i32(a->units)) >> 1)"
    assert "return" not in shift("8a 01 48 d1 e8", field.replace("i32", "i8"))
    word_field = field.replace("i32", "i16")
    assert shift("0f b7 01 c1 e8 1f", word_field) == "return (i32(u16(a->units)) < 0)"
    assert shift("0f b7 01 c1 e0 1e", word_field) == "return u32(u32(u16(a->units)) << 30)"
    assert shift("0f b7 c1 c1 e0 1e", "1010 u32 band(i16 n)\n") == "return u32(u32(u16(n)) << 30)"

    # Unsigned CMP conditions are about bits even when the field has a
    # signed name. A stored -1 is outside [0,24), not below the bound.
    day = "1010 i32 valid(Day* data)\n"
    for bits, cmp in ((8, "80"), (16, "66 83"), (32, "83")):
        sig = day+f"Day+0 i{bits} hour\n"
        body = f"31 c0 {cmp} 39 18 0f 92 c0"  # CMP [rcx],24; SETB AL
        expected = f"return (u{bits}(data->hour) < 24)"
        assert pe(body, sig, "", " c3") == expected
        brief, full, reads, asm = run(exe, path, ["explain 1010", "explain detail=full 1010",
                                                 "fields 1010", "asm @1 2"], sig)
        assert text(brief) == expected and expected+";" in text(full)
        assert text(reads) == f"data->hour +0x0 read{bits}"
        assert reads["lines"][0]["rva"] == asm["lines"][0]["rva"] == 0x1012
        assert text(asm).startswith("cmp ") and text(asm).endswith("setb al")
        assert pe(body, sig.replace(f"i{bits} hour", f"u{bits} hour"), "", " c3") == "return (data->hour < 24)"
        assert pe(body, day+"Day+0 i64 hour\n", "", " c3") == f"return (mem{bits}[data] < 24)"
        assert pe(body.replace("92", "9c"), sig, "", " c3") == f"return (i{bits}(data->hour) < 24)"
        assert pe(body.replace("92", "94"), sig, "", " c3") == "return (data->hour == 24)"
    # Preserve the width of a byte used through CL. Its upper register
    # still carries pointer bits, but CMP only observes the byte.
    names = "1010 i32 ahead(A* a, B* b)\nA+4 i8 rank\nB+5 i8 key\n"
    low = "8a 49 04 31 c0 3a 4a 05 0f 92 c0"
    for cc, op in (("92", "<"), ("93", ">="), ("96", "<="), ("97", ">")):
        code = low.replace("92", cc)
        assert pe(code, names, "", " c3") == f"return (u8(a->rank) {op} u8(b->key))"
        assert pe(code.replace("3a", "38"), names, "", " c3") == (
            f"v1 = a->rank\nreturn (u8(b->key) {op} u8(v1))")
    assert pe(low, names, "55 48 89 e5 ", " 5d c3") == "return (u8(a->rank) < u8(b->key))"
    full, reads, first, _, second = run(exe, path, [
        "explain detail=full 1010", "fields 1010", "asm @1 1", "fields 1010", "asm @2 1"], names)
    assert "return (u8(a->rank) < u8(b->key));" in text(full)
    assert [r["rva"] for r in reads["lines"]] == [0x1014, 0x1019]
    assert text(first).startswith("mov cl, ") and text(second).startswith("cmp cl, ")
    assert pe(low, names.replace("i8", "u8"), "", " c3") == "return (a->rank < b->key)"
    assert pe(low.replace("92", "9c"), names, "", " c3") == "return (i8(a->rank) < i8(b->key))"
    # SETcc compares the same low bits for both result declarations.
    exact = "return (u8(a->rank) < u8(b->key))"
    assert pe(low, names.replace("i32", "u8"), "", " c3") == exact
    assert pe(low.replace("3a", "40 3a"), names, "", " c3") == exact  # redundant REX
    assert "b->key" not in pe(low, "", "", " c3")
    # A mismatched field stays a raw read. The other field retains its
    # own unsigned comparison width.
    assert pe(low, names.replace("i8 rank", "i16 rank"), "", " c3") == (
        "return (u8(mem8[a + 4]) < u8(b->key))")
    assert pe(low, names.replace("i8 key", "i32 key"), "", " c3") == (
        "return (u8(a->rank) < u8(mem8[b + 5]))")
    repeated = pe(low.replace("49 04", "4a 05"), names, "", " c3")
    assert repeated.count("b->key") == 2     # neither read may be dropped
    high = pe(low.replace("3a 4a", "3a 6a"), names, "", " c3")
    assert ">> 8" in high and "u8(a->rank)" in high and " < u8(b->key)" in high, high
    wide = pe(low.replace("3a", "3b"), names, "", " c3")
    assert "0xffffffffffffff00" in wide and "mem32[b + 5]" in wide and "b->key" not in wide, wide
    assert "u8(b->key)" not in pe(low.replace("0f", "31 c0 0f"), names, "", " c3")  # flags overwritten

    # R8W on Win64. A copy through CX would change the second address.
    word = names.replace("i8", "i16")
    source = "66 44 8b 42 05 31 c0 66 44 3b 41 04 0f 96 c0"
    assert pe(source, word, "", " c3") == "return (u16(b->key) <= u16(a->rank))"
    assert pe(source.replace("3b", "39").replace("96", "97"), word, "", " c3") == (
        "v1 = b->key\nreturn (u16(a->rank) > u16(v1))")
    assert pe(source.replace("96", "9c"), word, "", " c3") == "return (i16(b->key) < i16(a->rank))"
    overlaps = "66 8b 4a 05 31 c0 66 3b 49 04 0f 92 c0"
    mixed = pe(overlaps, word, "", " c3")
    assert "a->rank" not in mixed and "mem16[" in mixed and mixed.count("b->key") == 1, mixed

    # Both magnitudes need independent widths. MOVZX into RAX can
    # leave a wide expression on AL. u8(-1) < u64(-127) would be true,
    # unlike the actual 255 < 129. Likewise 129 > 130 must be false
    # even when the RHS becomes unsigned in a dword comparison.
    pair = "1010 i32 unpack(Word* w, Word* u)\nWord+0 i8 letter\nWord+4 i32 label\n"
    for prefix in ("", "48 "):
        short = prefix+"0f b6 01 38 02 0f 92 c0 0f b6 c0"
        assert pe(short, pair, "", " c3") == "v1 = w->letter\nreturn (u8(u->letter) < u8(v1))"
        wide = prefix+"0f b6 01 3b 41 04 0f 97 c0 0f b6 c0"
        assert pe(wide, pair, "", " c3") == "return (u8(w->letter) > u32(w->label))"
    flipped = "0f b6 09 31 c0 39 4a 04 0f 92 c0"
    assert pe(flipped, pair, "", " c3") == "v1 = w->letter\nreturn (u32(u->label) < u8(v1))"
    copied = "0f b6 01 48 89 c1 31 c0 38 0a 0f 92 c0"
    assert pe(copied, pair, "", " c3") == "v1 = w->letter\nreturn (u8(u->letter) < u8(v1))"
    # Extract AL only after the full raw word read. Keep arithmetic
    # and selection tails outside comparison-result recovery.
    unknown = "0f b7 01 38 02 0f 92 c0 0f b6 c0"
    assert pe(unknown, pair, "", " c3") == "v1 = mem16[w]\nreturn (u8(u->letter) < u8(v1))"
    post = "48 0f b6 01 38 02 0f 92 c0 0f b6 c0 83 c0 02"
    assert "u8(u->letter)" not in pe(post, pair, "", " c3")
    select = "8b 41 04 ba 18 00 00 00 39 d0 0f 47 c2"
    assert pe(select, pair, "", " c3") == "return min(w->label, 24)"
    reverse = day.replace("data)", "data, i32 n)")+"Day+0 i32 hour\n"
    assert pe("31 c0 3b 11 0f 92 c0", reverse, "", " c3") == "return (u32(n) < u32(data->hour))"

    # A negative reciprocal occurs in leap-year arithmetic. The SHR must
    # extract the product sign, not the sign of the original year.
    year = "1010 u32 adjust(i32 year)\n"
    load_year = "89 4d f8 48 63 45 f8 "

    def reciprocal(m, shift):
        return (load_year+"48 69 c0 "+struct.pack("<i", -m).hex()+
                f" 48 89 c2 48 c1 ea 3f 48 c1 f8 {shift:02x} 01 d0")

    for d, shift in ((641, 32), (10, 34), (100, 37), (400, 39), (1000000, 50)):
        m = ((1 << shift) + d - 1) // d
        assert 0 < ((m*d - (1 << shift)) << 31) < 1 << shift
        code = reciprocal(m, shift)
        assert pe(code, year) == f"return u32(i32(year) / -{d})"
        if shift == 32:  # Logical and arithmetic shifts have identical low dwords here.
            assert pe(code.replace("f8 20", "e8 20"), year) == f"return u32(i32(year) / -{d})"
        for y in (-(1 << 31), -d-1, -d, -d+1, -1, 0, 1, d-1, d, d+1, (1 << 31)-1):
            p = -m*y
            assert -(1 << 63) <= p < (1 << 63)
            assert (p >> shift) + (p < 0) == (1 if y < 0 else -1) * (abs(y) // d)

    m = 0x51eb851f
    code = reciprocal(m, 37)
    assert pe(code.replace("01 d0", "01 c2 89 d0"), year) == "return u32(i32(year) / -100)"
    for bad in (reciprocal(1 << 30, 32),       # exact: 4*(-2^30) >> 32 plus one gives 0
                reciprocal(0x55555556, 32),    # INT_MIN: 715827883, not 715827882
                reciprocal(m+1, 37),           # insufficient error bound
                reciprocal(m, 31), reciprocal(m, 63),
                code.removesuffix(" 01 d0"),   # no correction
                code.replace("ea 3f", "ea 3e"),
                code.replace("f8 25", "e8 25"),  # logical high shift
                code.replace("01 d0", "c1 f9 1f 29 c8"),  # input sign mask
                code.replace("48 89 c2", "48 63 d1"),     # input sign bit
                code.replace("48 89 c2", "48 63 d1 48 69 d2 1f 85 eb 51"),  # opposite product
                code.replace("48 89 c2", "48 63 d1 48 69 d2 99 99 99 99"),  # different product
                code.replace("48 89 c2", "ff c1 48 63 d1 48 69 d2 e1 7a 14 ae"),  # changed input
                code.replace("48 63 45 f8", "8b 45 f8"),  # no sign extension
                code.replace("48 69 c0 e17a14ae", "ba e1 7a 14 ae 48 0f af c2")):  # positive u32
        assert bad != code and " / " not in pe(bad, year), bad

    # A negative signed word still has a nonnegative high byte. With
    # sample=-256 the result is 255, not -1, and AH < 128 is false.
    sample = "1010 i32 high(Sample* item, i32 spare)\nSample+4 i16 sample\nSample+6 i8 code\n"
    word = "0f b7 41 04 "
    high = "0f b6 c4"
    expected = "return (u16(item->sample) >> 8)"
    for body in (word+high, "66 8b 41 04 "+high, "0f b7 49 04 0f b6 c5", "0f b7 51 04 0f b6 c6"):
        assert pe(body, sample, "", " c3") == expected
        full, read, asm = run(exe, path, ["explain detail=full 1010", "fields 1010", "asm @1 2"], sample)
        assert expected+";" in text(full) and text(read) == "item->sample +0x4 read16"
        assert read["lines"][0]["rva"] == asm["lines"][0]["rva"] == 0x1010
        assert asm["lines"][1]["rva"] == 0x1014
    assert pe(word+high+" 8d 04 40", sample, "", " c3") == expected+" * 3"
    below = word+"80 fc 80 0f 92 c0 0f b6 c0"
    assert pe(below, sample, "", " c3") == "return ((u16(item->sample) >> 8) < 128)"
    # A word such as 0xc800 has AH=200, not -56. SETA leaves that
    # high byte intact; only a byte result is wholly defined by AL.
    status = "1010 u8 exited(Sample* item)\nSample+4 i16 sample\n"
    above = word+"80 fc c7 0f 97 c0"
    for kind in ("bool", "i8", "u8"):
        assert pe(above, status.replace("u8", kind), "", " c3") == "return ((u16(item->sample) >> 8) > 199)"
    assert pe(above, status.replace("i16", "u16"), "", " c3") == "return ((item->sample >> 8) > 199)"
    for kind, reg in (("i16", "ax"), ("i32", "eax"), ("i64", "rax")):
        assert pe(above, status.replace("u8", kind), "", " c3").endswith("return "+reg)
    for kind in ("i8", "i32"):
        assert "mem16[item + 4]" in pe(above, status.replace("i16", kind), "", " c3")
    assert "sample" not in pe(above, "", "", " c3")
    for other in (above.replace("fc", "f8"), above.replace("97 c0", "97 c2"),
                  above.replace("80 fc", "b4 00 80 fc"), above.replace("80 fc", "40 80 fc")):
        assert "u16(item->sample) >> 8" not in pe(other, status, "", " c3")
    # MOV AX changes neither the already-proven high byte nor the byte ABI.
    above_ax = "66 8b 41 04 80 fc c7 0f 97 c0"
    expect_ax = "return ((u16(item->sample) >> 8) > 199)"
    for kind in ("u8", "i8", "bool"):
        assert pe(above_ax, status.replace("u8", kind), "", " c3") == expect_ax
    assert pe(above_ax, status.replace("i16", "u16"), "", " c3") == "return ((item->sample >> 8) > 199)"
    full, read, raw = run(exe, path, ["explain detail=full 1010", "fields 1010", "asm @1 4"], status)
    assert expect_ax+";" in text(full)
    assert text(read) == "item->sample +0x4 read16"
    assert [r["rva"] for r in read["lines"]] == [0x1010]
    assert [r["rva"] for r in raw["lines"]] == [0x1010, 0x1014, 0x1017, 0x101a]
    for kind in ("i16", "i32", "i64"):
        wide = pe(above_ax, status.replace("u8", kind), "", " c3")
        assert "al=" in wide and expect_ax not in wide
    for kind in ("i8", "i32"):
        assert "mem16[item + 4]" in pe(above_ax, status.replace("i16", kind), "", " c3")
    assert "sample" not in pe(above_ax, "", "", " c3")
    for other in (above_ax.replace("97 c0", "9f c0"),     # signed SETG
                  above_ax.replace("80 fc", "b4 00 80 fc"),  # AH redefined
                  above_ax.replace("66 8b", "67 66 8b"),   # noncanonical address size
                  above_ax.replace("80 fc", "40 80 fc")):  # REX does not select AH
        assert "u16(item->sample) >> 8" not in pe(other, status, "", " c3")
    assert pe(word+high, sample.replace("i16", "u16"), "", " c3") == "return (item->sample >> 8)"
    assert pe(word+high, sample.replace("i16", "i8"), "", " c3") == "return (mem16[item + 4] >> 8)"
    assert pe(word+"0f b6 c0", sample, "", " c3") == "return u8(item->sample)"
    assert pe(word+high+" 25 ff 00 00 00", sample, "", " c3").endswith(" & 255")
    # A REX selects SPL, not AH. A partial AL write cannot supply AH;
    # updating either half is outside this single-use word proof.
    assert "spl" in pe(word+"40 "+high, sample, "", " c3")
    assert "ah" in pe("8a 41 06 "+high, sample, "", " c3")
    for update in ("8a 61 06 ", "8a 41 06 "):
        assert "item->code" in pe(word+update+high, sample, "", " c3")

    # The result byte does not determine the comparison width or its sign.
    # Clang sometimes masks its already-boolean result before MOVZX.
    for bits, cmp in ((8, "88 4d f8 38 55 f8 "), (16, "66 89 4d f8 66 39 55 f8 "),
                      (32, "89 4d f8 39 55 f8 "), (64, "48 89 4d f8 48 39 55 f8 ")):
        sig = f"1010 u32 below(u{bits} lhs, u{bits} rhs)\n"
        assert pe(cmp+"0f 9c c0 0f b6 c0", sig) == f"return (i{bits}(lhs) < i{bits}(rhs))"
        assert pe(cmp+"0f 92 c0 24 01 0f b6 c0", sig) == "return (lhs < rhs)"
    assert pe("48 89 4d f8 48 83 7d f8 ff 0f 94 c0 0f b6 c0", "1010 u32 same(i64 lhs)\n") == (
        "return (u64(lhs) == 0xffffffffffffffff)")

    # A year stored as a signed short can equal -44, not the promoted
    # positive literal 0xffd4. The encoded imm8 is sign-extended by CMP.
    date = "1010 i32 check(Entry* rec)\nEntry+4 i16 stamp\n"
    early = "31 c0 66 83 79 04 d4 0f 94 c0"
    valid = "66 81 79 04 00 80 0f 95 c0"
    assert pe(early, date, "", " c3") == "return (u16(rec->stamp) == 0xffd4)"
    assert pe(valid, date.replace("i32", "bool"), "", " c3") == (
        "return (u16(rec->stamp) != 0x8000)")
    assert pe(early, date.replace("i16", "u16"), "", " c3") == "return (rec->stamp == 0xffd4)"
    assert pe(early, date.replace("i16", "i32"), "", " c3") == "return (mem16[rec + 4] == 0xffd4)"
    assert pe(early.replace(" d4 ", " 7f "), date, "", " c3") == "return (rec->stamp == 127)"
    # No change to other flag producers, mixed return registers or a
    # following use of AH. A partial SETZ does not define a full EAX.
    for body in (early.replace("0f 94", "85 d2 0f 94"), early[:-2]+"c2 0f b6 c2",
                 early+" 0f b6 c4", early[6:]):
        assert "u16(rec->stamp)" not in pe(body, date, "", " c3")

    # A complete byte predicate tests the actual stored pattern, including
    # metadata that spells the slot signed, unsigned, or bool.
    byte_decl = "1010 bool byte_sentinel(Entry* rec)\nEntry+4 i8 tag\n"
    byte_ff = "80 79 04 ff 0f 94 c0"
    for ty in ("i8", "u8", "bool"):
        sig = byte_decl.replace("i8 tag", ty+" tag")
        assert pe(byte_ff, sig, "", " c3") == "return (bits8(rec->tag) == 0xff)"
        assert pe(byte_ff.replace("94", "95"), sig, "", " c3") == "return (bits8(rec->tag) != 0xff)"
    fields, anchor, raw = run(exe, path, [
        "fields 1010", "asm @1 1", "asm func:1010 8"], byte_decl)
    assert text(fields) == "rec->tag +0x4 read8" and fields["lines"][0]["rva"] == 0x1010
    assert text(anchor) == "cmp byte ptr [rcx+0x04], 0xFF"
    assert [r["rva"] for r in raw["lines"]] == [0x1010, 0x1014, 0x1017]
    assert pe(byte_ff.replace("ff", "00").replace("94", "95"), byte_decl, "", " c3") == (
        "return (rec->tag != 0)")
    # The return shape does not decide how a byte comparison promotes.
    # All of these have one real byte read and compare the very same bits.
    for body in ("80 79 04 e6 0f 94 c0", "40 80 79 04 e6 0f 94 c0",
                 "55 48 89 e5 80 79 04 e6 0f 94 c0 5d",
                 "8a 41 04 3c e6 0f 94 c0", "0f b6 41 04 3c e6 0f 94 c0",
                 "0f b6 51 04 89 d0 3d e6000000 0f 94 c0"):
        assert pe(body, byte_decl, "", " c3") == "return (bits8(rec->tag) == 0xe6)"
    assert pe("31 c0 "+byte_ff, byte_decl.replace("bool byte_", "u32 byte_"), "", " c3") == (
        "return (bits8(rec->tag) == 0xff)")
    assert pe("0f b6 41 04 83 f8 e6 0f 94 c0", byte_decl, "", " c3") == (
        "return (bits8(rec->tag) == 0xffffffe6)")
    assert pe("0f be 41 04 83 f8 e6 0f 94 c0", byte_decl, "", " c3") == (
        "return (u32(i8(rec->tag)) == 0xffffffe6)")
    assert pe("80 79 04 e6 75 03 b0 01 c3 30 c0", byte_decl, "", " c3") == (
        "v1 = rec->tag\nreturn bits8(v1) == 0xe6")
    assert pe("80 79 04 e6 75 02 89 11", byte_decl, "", " c3") == (
        "if (bits8(rec->tag) == 0xe6) [rcx]=edx\nret")
    for ty, expr in (("i8", "rec->tag == 1"), ("bool", "bits8(rec->tag) == 0x1")):
        assert pe(byte_ff.replace("ff", "01"), byte_decl.replace("i8 tag", ty+" tag"), "", " c3") == (
            "return ("+expr+")")
    overwritten = pe("0f b6 41 04 8b 41 08 3c e6 0f 94 c0", byte_decl+"Entry+8 u32 code\n", "", " c3")
    assert "bits8" not in overwritten and "rec->code" in overwritten, overwritten
    for body in ("8a 41 04 3a 41 05 0f 94 c0", "0f b6 41 04 0f b6 51 05 39 d0 0f 94 c0"):
        assert pe(body, byte_decl+"Entry+5 u8 spare\n", "", " c3") == (
            "return (bits8(rec->tag) == bits8(rec->spare))")
        assert pe(body, byte_decl+"Entry+5 i8 spare\n", "", " c3") == "return (rec->tag == rec->spare)"
    for body, sig in (
        (byte_ff, ""),
        (byte_ff, byte_decl.replace("i8 tag", "i16 tag")),
        (byte_ff.replace("94", "9c"), byte_decl),
    ):
        assert "bits8(" not in pe(body, sig, "", " c3")

    mask = "89 4d fc f7 45 fc 08 00 00 00 0f 95 c1 80 e1 01 0f b6 c1"
    assert pe(mask) == "return ((nItems & 8) != 0)"
    row, anchor = run(exe, path, ["explain 1010 1", "asm @1 1"], decl)
    assert text(anchor) == "setnz cl" and row["lines"][0]["rva"] == anchor["lines"][0]["rva"]
    for tail in ("0f 92 c4 0f b6 c4",                # high byte
                 "0f 92 c0 0f b6 c4",                # observes stale AH
                 "0f 92 c0 0f b6 c1",                # different register
                 "0f 92 c0 24 02 0f b6 c0",          # not identity
                 "0f 92 c0 34 01 0f b6 c0",          # inverted
                 "0f 92 c0 24 01 11 c2 0f b6 c0",    # AND flags consumed
                 "0f 92 c0 24 01 0f b6 c0 83 d0 00", # still live after MOVZX
                 "0f 92 c0",                         # stale high bits
                 "0f 90 c0 0f b6 c0",                # overflow, not order
                 "0f 92 c0 0f be c0",                # not MOVZX
                 "0f 92 c0 0f b6 c8",                # not a return register
                 "0f 92 45 f8 0f b6 45 f8"):         # writes memory
        out = pe("89 4d f8 39 55 f8 "+tail)
        assert "[rbp" in out and "local1" not in out, (tail, out)

    arg = "1010 u64 total(u64 a, u64 b, u64 c, u64 d, u64 fee)\n"
    add = "48 89 4d f8 48 8b 45 f8 48 03 45 30"
    assert pe(add, arg) == "local1 = fee\nreturn u64(a + local1)"
    assert "mem64[entry_rsp + 40]" in pe(add, arg.replace("u64 fee", "u32 fee"))
    assert "mem64[entry_rsp + 40]" in pe(add, "")
    # The guard and the returned byte must agree. A signed -125
    # represents 131: read code for 131, but not for 132. A code of -1
    # on the first path returns 255, distinct from the other path's -1.
    gate = "1010 i32 detour(Stop* fare)\nStop+0 i8 zone\nStop+4 i8 code\nStop+8 u32 due\n"
    compare, preset = "80 39 83 ", "b8 ff ff ff ff "
    read = "0f b6 41 04 "
    guarded = preset+compare+"77 04 "+read
    correct = "v1 = fare->zone\nreturn (u8(v1) > 131 ? 0xffffffff : u8(fare->code))"
    assert pe(guarded, gate, "", "c3") == correct
    assert pe(guarded, gate, "55 48 89 e5 ", "5d c3") == correct
    assert pe(guarded, gate.replace("i8", "u8"), "", "c3") == (
        "v1 = fare->zone\nreturn (v1 > 131 ? 0xffffffff : fare->code)")
    # MOV between CMP and JA preserves both CF and ZF; the dword load
    # on fallthrough needs no extension of its own.
    assert pe(compare+preset+"77 03 8b 41 08 ", gate, "", "c3") == (
        "v1 = fare->zone\nreturn (u8(v1) > 131 ? 0xffffffff : fare->due)")
    gap = "0f 1f 44 00 00 "
    split = compare+"77 0a "+read+"c3 "+gap+preset
    assert pe(split, gate, "", "c3") == correct
    full, first, cmp_row, second, branch_row, fields, value_row = run(
        exe, path, ["explain detail=full 1010", "explain 1010 1", "asm @1 1",
                    "explain 1010 1 1", "asm @1 1", "fields 1010", "asm @2 1"], gate)
    assert text(full).splitlines() == [s+";" for s in correct.splitlines()]
    assert [text(first), text(second)] == correct.splitlines()
    assert [x["lines"][0]["rva"] for x in (first, cmp_row, second, branch_row, value_row)] == [
        0x1010, 0x1010, 0x1013, 0x1013, 0x1015]
    assert [x["rva"] for x in fields["lines"]] == [0x1010, 0x1015]
    # Reject a non-padding gap, uncertain load width or different sink
    # as a unit. Neither cast should appear without the whole proof.
    for code, sig in ((split.replace(gap, "b8 01 00 00 00 "), gate),
                      (guarded, gate.replace("i8 code", "i16 code")),
                      (guarded, gate.replace("i32", "i16")),
                      (guarded.replace("0f b6", "0f be"), gate)):
        assert "u8(" not in pe(code, sig, "", "c3")
    assert "u8(v1)" not in pe(compare+"31 c0 77 04 "+read, gate, "", "c3")

    # Every incoming load has its own row even if the first copy is dead.
    twice = "89 4d fc 8b 45 30 8b 45 30 03 45 fc"
    assert pe(twice, arg.replace("u64", "u32")) == "local1 = fee\nlocal2 = fee\nreturn u32(local2 + a)"

    # A read/modify/write consumes the previous version. EAX snapshots the
    # first sum before the second update; reading it as local2 would be wrong.
    update = "89 4d fc 01 55 fc 8b 45 fc 83 45 fc 03 03 45 fc"
    assert pe(update).splitlines() == ["local1 = u32(nItems + unitCost)",
                                       "local2 = u32(local1 + 3)", "return u32(local1 + local2)"]
    assert pe("89 4d fc 8b 45 fc 89 55 fc 03 45 fc") == (
        "local1 = unitCost\nreturn u32(nItems + local1)")  # full redefinition, not +=
    # The increment wraps in the slot *before* sign or zero extension.
    for bits, op, sx, zx in ((8, "88 4d fe 80 45 fe 01", "be", "b6"),
                             (16, "66 89 4d fe 66 83 45 fe 01", "bf", "b7")):
        value = f"local1 = u{bits}(nItems + 1)\nreturn "
        assert pe(op+" 0f "+sx+" 45 fe") == value+f"u32(i{bits}(local1))"
        assert pe(op+" 0f "+zx+" 45 fe") == value+"local1"
    for bad in ("89 4d fc 8b 45 fc 01 54 24 0c 03 45 fc",    # same address, different base
                "89 4d fc 8b 45 fc 66 01 55 fc 03 45 fc",    # partial RMW
                "89 4d fc 8b 45 fc f0 01 55 fc 03 45 fc",    # atomic operation
                "89 4d fc 8b 45 fc 01 55 fc 13 45 fc",       # carry is consumed
                "01 55 fc 8b 45 fc",                         # no prior value
                band.replace("76 0b", "83 45 f4 01 76 0b")): # flags changed after CMP
        out = pe(bad)
        assert "[rbp" in out and "local1" not in out, out

    # A rejected leaf must not publish a prefix of its recovered locals.
    for extra in ("88 55 fd",                 # partial overwrite
                  "89 54 24 0c",              # same address through RSP
                  "48 8d 55 fc",              # address taken
                  "48 89 e2",                 # alias of RSP
                  "ff d2",                    # unknown callee
                  "48 83 ec 08 48 83 c4 08",  # dynamic stack
                  "8b 54 85 fc",              # indexed read
                  "8b 55 f8",                 # uninitialized
                  "0f b7 55 fc",              # overlapping narrow read
                  "8b 12",                    # unrelated pointer
                  "89 55 f8",                 # unread store
                  "89 55 00",                 # saved frame pointer
                  "67 8b 55 fc",              # wrong address width
                  "89 c8 13 c2"):             # ADC consumes flags
        out = pe("89 4d fc "+extra+" 8b 45 fc")
        assert "[rbp-4]" in out and "local1" not in out, (extra, out)
    for bad in (band.replace("89 45 f0 eb", "89 45 ec eb"),  # distinct arm locations
                band.replace("76 0b", "70 0b"),              # JO not an ordering relation
                band.replace("8b 45 f4 03", "90 90 90 03")): # EAX differs at join
        out = pe(bad)
        assert "[rbp" in out and "local1" not in out, out
    assert "[rbp" in pe(band, tail=" 48 83 c4 08 5d c3")
    assert "[rbp" in pe(band, decl.replace("tax", "local1"))

    # A skipped update keeps the latest definition, not the entry spill.
    guard = "89 4d fc 83 45 fc 02 83 7d fc 03 76 03 29 55 fc 8b 45 fc"
    assert pe(guard).splitlines() == ["local1 = u32(nItems + 2)",
                                      "local2 = local1 > 3 ? u32(local1 - unitCost) : local1",
                                      "return local2"]
    # Both arms supply EAX directly and join at the first restore.
    terminal = "89 4d fc 3b 55 fc 73 07 8b 45 fc 03 c2 eb 05 8b 45 fc 2b c2"
    assert pe(terminal) == "return (unitCost < nItems ? u32(nItems + unitCost) : u32(nItems - unitCost))"
    for bad in (
            guard.replace("76 03 29 55 fc", "76 06 8b 45 30 29 45 fc"),    # conditional input load
            guard.replace("76 03 29 55 fc 8b", "76 05 89 c8 29 45 fc 03"), # EAX live on one arm
            "83 f9 03 76 03 89 55 fc 8b 45 fc",                            # missing definition
            terminal.replace("eb 05", "eb 09"),                            # skips stack restore
            terminal.replace("8b 45 fc 2b c2", "8b 55 fc 2b d1"),         # no EAX on second arm
            terminal.replace("8b 45 fc 2b c2", "8a 45 fc 2a c2")):        # AL only
        out = pe(bad)
        assert "[rbp" in out and "local1" not in out, out

    # PUSH RAX as private space, with explicit ADD RSP,8 release. Its
    # initial contents are unknown, even for the bytes not overwritten.
    reserve, release = "55 50 48 89 e5 ", " 48 83 c4 08 5d c3"
    pair = "89 4d 04 89 55 00 8b 45 04 03 45 00"
    assert pe(pair, decl, reserve, release) == "return u32(nItems + unitCost)"
    for bad in ("89 4d 04 8b 45 00",           # uninitialized half
                "89 4d 04 48 8b 45 00",        # includes old bytes
                "8b 45 04 89 4d 04 03 45 04", # read before definition
                "89 4d 04 48 8d 55 04 8b 45 04",
                "89 4d 04 ff d2 8b 45 04",    # call
                "89 4d 04 cc 8b 45 04",       # trap
                "89 4d 04 c3 8b 45 04"):      # early RET
        assert "[rbp" in pe(bad, decl, reserve, release)
    assert "[rbp" in pe(pair, decl, reserve, " 48 83 c4 10 5d c3")
    assert "pop rcx" in pe(pair, decl, reserve, " 59 5d c3")
    assert "pop rcx" in pe("89 4c 24 04 8b 44 24 04", decl, "50 ", " 59 c3")

    # Optimized Win64: saving a second register moves both stack inputs.
    # A 32-bit LEA observes only the low 32 bits of its base and index.
    saved = "55 56 48 89 e5 "
    restore = " 5e 5d c3"
    order = "1010 u32 sale(u32 nItems, u32 b, u32 c, u32 d, u32 delivery, u32 tax)\n"
    subtotal = "8b 75 38 8b 45 40 8d 04 70 03 c1"
    assert pe(subtotal, order, saved, restore) == (
        "local1 = delivery\nlocal2 = tax\nreturn u32(local2 + local1 * 2 + nItems)")
    assert pe("8b 75 38 8d 04 71", order, saved, restore) == (
        "local1 = delivery\nreturn u32(nItems + local1 * 2)")
    for code, prefix, tail, signature in (
            (subtotal, saved, " 5f 5d c3", order),                    # wrong restore
            (subtotal, "55 48 89 e5 ", " 5d c3", order),            # unsaved RSI
            ("03 75 38 8d 04 71", saved, restore, order),           # old RSI is not an argument
            ("8b 75 38 48 8d 04 71", saved, restore, order),        # unknown high input
            (subtotal, saved, restore, order.replace("u32 tax", "u8 tax"))):
        out = pe(code, signature, prefix, tail)
        assert "[rbp" in out and "local1" not in out, out

    # ELF SysV permits a red-zone spill below entry RSP, not below -128.
    target = root/"leaf.so"

    def elf(body):
        data, body = elf_image(), bytes.fromhex(body)
        assert len(body) <= 16
        data[0x220:0x220+len(body)] = body
        for offset in (0x440, 0x540):
            struct.pack_into("<Q", data, offset, len(body))
        target.write_bytes(data)
        signature = "add_tax u32 price(u32 cost, u32 b, u32 c, u32 d, u32 e, u32 f, u32 tax)\n"
        return text(run(exe, target, ["explain add_tax 50"], signature)[0])

    assert elf("89 7c 24 80 8b 44 24 80 03 44 24 08 c3") == "local1 = tax\nreturn u32(cost + local1)"
    assert "[rsp" in elf("89 bc 24 7cffffff 8b 84 24 7cffffff c3")
    assert elf("55 48 89 e5 8b 45 10 8d 04 47 5d c3") == "local1 = tax\nreturn u32(cost + local1 * 2)"
    # A verified SysV stack argument also starts as a read marker.
    assert elf("31 c0 83 7c 24 08 07 0f 92 c0 c3") == "return (tax < 7)"
    week = "add_tax i32 active(i32 a, i32 b, i32 c, i32 d, i32 e, i32 f, i32 delta)\n"
    assert text(run(exe, target, ["explain add_tax"], week)[0]) == "return (u32(delta) < 7)"
    check_reverse_byte_order(exe, root)
    check_named(exe, root)
    check_split_exits(exe, root)


def check_reverse_byte_order(exe, root):
    # The same ordinary C predicate was compiled as these two sequences.
    # Clang loads via RSI first; GCC loads via RDI and uses MOVZX, not XOR.
    target = root/"reverse_byte.so"
    signature = "1020 i32 above_limit(Meter* m, Filter* f)\nMeter+5 i8 code\nFilter+1 i8 limit\n"

    def show(body, commands):
        data, code = elf_image(), bytes.fromhex(body)
        data[0x220:0x220+len(code)] = code
        for offset in (0x440, 0x540):
            struct.pack_into("<Q", data, offset, len(code))
        target.write_bytes(data)
        return run(exe, target, commands, signature)

    leaf, fields, asm, origin = show("8a 4e 01 31 c0 3a 4f 05 0f 92 c0 c3", [
        "explain 1020", "fields 1020", "asm func:1020 16", "origin rva:1025,cl"])
    assert text(leaf) == "return (u8(f->limit) < u8(m->code))"
    assert [r["rva"] for r in asm["lines"]] == [0x1020, 0x1023, 0x1025, 0x1028, 0x102b]
    assert [(r["rva"],r["text"]) for r in fields["lines"]] == [
        (0x1020, "f->limit +0x1 read8"), (0x1025, "m->code +0x5 read8")]
    assert origin["lines"][0]["rva"] == 0x1020 and text(origin).startswith("mov cl, [rsi")

    for reg, cmp in (("4e", "4f"), ("56", "57")):
        for cc, op in (("92", "<"), ("93", ">="), ("96", "<="), ("97", ">")):
            body = f"8a {reg} 01 31 c0 3a {cmp} 05 0f {cc} c0 c3"
            direct, full = show(body, ["explain 1020", "explain detail=full 1020"])
            expected = f"return (u8(f->limit) {op} u8(m->code))"
            assert text(direct) == expected and expected+";" in text(full), (body, direct, full)
            swapped = show(body.replace("3a", "38"), ["explain 1020"])[0]
            assert text(swapped) == f"v1 = f->limit\nreturn (u8(m->code) {op} u8(v1))", swapped

    leaf, fields, asm = show("0f b6 47 05 38 46 01 0f 92 c0 0f b6 c0 c3", [
        "explain 1020", "fields 1020", "asm func:1020 16"])
    assert text(leaf) == "v1 = m->code\nreturn (u8(f->limit) < u8(v1))"
    assert [(r["rva"],r["text"]) for r in fields["lines"]] == [
        (0x1020, "m->code +0x5 read8"), (0x1024, "f->limit +0x1 read8")]
    assert [r["rva"] for r in asm["lines"]] == [0x1020, 0x1024, 0x1027, 0x102a, 0x102d]


def check_split_exits(exe, root):
    path = root/"exits.so"
    decl = "add_tax u32 share(u32 value, u32 rate)\n"
    head = "55 48 89 e5 "
    arms = "39 f7 76 05 8d 47 01 5d c3 8d 46 01 5d c3"

    def show(code, commands=("explain 1020 60",)):
        data, body = elf_image(), bytes.fromhex(code)
        assert len(body) <= 32
        data[0x448:0x460] = bytes(24)  # Remove the next symbol at 0x1030.
        data[0x220:0x220+len(body)] = body
        for offset in (0x440, 0x540):
            struct.pack_into("<Q", data, offset, len(body))
        path.write_bytes(data)
        return run(exe, path, commands, decl)

    expected = "return (value <= rate ? u32(rate + 1) : u32(value + 1))"
    row, full, asm, first, last = show(head+arms, [
        "explain 1020 60", "explain detail=full 1020 60", "asm func:1020 60",
        "asm 102c 1", "asm 1031 1"])
    assert text(row) == expected and expected+";" in text(full)
    assert [s["rva"] for s in asm["lines"] if s["text"] == "ret"] == [0x102c, 0x1031]
    assert [s["rva"] for s in asm["lines"] if s["text"] == "pop rbp"] == [0x102b, 0x1030]
    assert text(first) == text(last) == "ret"
    # A conditional edge may land on a complete POP; RET, not bypass the POP.
    early = "89 f8 85 ff 74 04 ff c0 5d c3 "
    assert text(show(head+early+"5d c3")[0]) == "return (value == 0 ? 0 : u32(value + 1))"
    for code in (arms.replace("5d", "5b", 1),    # other register
                 arms.replace("5d", "90", 1),    # missing first restore
                 arms[:-5]+"90 c3",               # missing last restore
                 arms.replace("76 05", "76 06"),  # jumps into LEA
                 arms.replace("8d 46 01", "8d 45 01"),  # uses RBP
                 arms.replace("8d 46 01", "8b 46 01"),  # reads memory
                 early+"85 f6 74 01 5d c3",       # conditional jump straight to RET
                 early+"eb 00 5d c3",             # direct JMP into the restore
                 early+"53 5b 5d c3",             # extra pair of stack operations
                 early+"53 50 5b 58 5d c3",       # crossed saves and restores
                 early+"89 fb 5d c3",             # clobbers a callee-saved register
                 early+"5b 5d c3",                # wrong restore order
                 early+"5d 90 c3",                # not an adjacent pair
                 early+"5d cb",                   # far return
                 early+"5d",                      # incomplete tail
                 early+"cc 5d c3",                # exception
                 early+"ff d7 5d c3",             # call
                 early+"5d c3 90"):               # unvisited trailing byte
        out = text(show(head+code)[0])
        assert not out.startswith("return "), (code, out)


def named_charge(version=5, issue="", intervals=None):
    # A scalar formula with an indexed CFA and a source variable in [rsp].
    # Use separate location ranges rather than inferring liveness across gaps.
    from test_native_debug import indexed_frame, u32, with_elf
    abbrev = bytes([
        1, 0x11, 1, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x40, 24, 0, 0,
        4, 5, 0, 3, 8, 0x49, 19, 0, 0,
        5, 0x34, 0, 3, 8, 0x49, 19, 2, 24, 0, 0,
        6, 0x34, 0, 3, 8, 0x49, 19, 2, 23, 0, 0,
        7, 0x0b, 1, 0, 0, 0])
    # sub rsp,24; fee = units * 3; return fee + units
    prefix = "48 83 ec 18 8d 04 7f 89 04 24 "
    body = {"rewrite": "8b 04 24 89 3c 24 03 04 24",
            "narrow": "0f b7 04 24",
            "call": "ff d7 8b 04 24",
            "escape": "48 8d 14 24 8b 04 24"}.get(issue, "8b 04 24")
    code = bytes.fromhex(prefix + body + " 01 f8 48 83 c4 18 c3")
    va = 0x401020
    header = struct.pack("<HBBI", 5, 1, 8, 0) if version == 5 else struct.pack("<HIB", 4, 0, 8)
    info = bytearray(4) + header
    info += b"\x01"
    scalar = u32(len(info))
    info += b"\x02\x04\x07\x03add_tax\0" + scalar + struct.pack("<QI", va, len(code)) + b"\x01\x9c"
    info += b"\x04units\0" + scalar
    loc = b"\x02\x91\x60"  # DW_OP_fbreg -32
    label = {"collision": b"arg1", "register": b"eax"}.get(issue, b"fee")
    sections = {}
    if intervals is None:
        info += b"\x05" + label + b"\0" + scalar + loc
    else:
        info += b"\x06fee\0" + scalar + u32(12)
        rows = b"".join(struct.pack("<BQB", 8, va+start, size) + loc for start, size in intervals) + b"\0"
        sections[".debug_loclists"] = struct.pack("<IHBBI", len(rows)+8, 5, 8, 0, 0) + rows
    if issue == "duplicate":
        info += b"\x05fee\0" + scalar + b"\x02\x91\x64"
    if issue == "nested":
        info += b"\x07\x05fee\0" + scalar + loc + b"\0"
    if issue == "overlap":
        info += b"\x05other\0" + scalar + b"\x02\x91\x62"
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev, **sections})
    data[0x448:0x460] = bytes(24)  # Remove the sample's next symbol at 0x1030.
    data[0x220:0x220+len(code)] = code
    for off in (0x440, 0x540):
        struct.pack_into("<Q", data, off, len(code))
    rules = bytes([0x44, 0x0e, 24 if issue == "cfa" else 32, 0x40+len(code)-5, 0x0e, 8])
    return indexed_frame(data, len(code), rules)


def check_read_names(exe, root):
    path = root/"read_names.dll"
    # The first load uses the second pointer. It must not shadow the
    # address used by the comparison, even with a declared v1, v2 pair.
    for bits, rex in ((32, ""), (64, "48 ")):
        code = rex+"8b 02 "+rex+"39 01 0f 94 c0 0f b6 c0 c3"
        path.write_bytes(program([bytes.fromhex(code)])[0])
        decl = "1000 i32 equal(void* v1, void* v2)\n"
        brief, full, first, second, asm = run(exe, path, [
            "explain 1000", "explain detail=full 1000", "explain 1000 1", "next", "asm @1 1"], decl)
        expect = [f"v3 = mem{bits}[v2]", f"return (mem{bits}[v1] == v3)"]
        assert text(brief).splitlines() == expect
        assert text(full).splitlines() == [s+";" for s in expect]
        assert [text(first), text(second)] == expect
        ip = 0x1002 if bits == 32 else 0x1003
        assert second["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip
        assert text(asm).startswith("cmp ") and "[rcx]" in text(asm)

    # The second load is bound inside the nonempty arm. It has two
    # consumers. Both accesses must still resolve to fields of that pointer.
    code = "44 8b 41 08 31 c0 41 39 d0 76 0a 4c 8b 09 41 8b 41 04 41 03 01 c3"
    path.write_bytes(program([bytes.fromhex(code)])[0])
    fields = "Map+0 Cell* cells\nMap+8 u32 length\nCell+0 u32 low\nCell+4 u32 high\n"
    for base, pos, size, ptr in (("v1", "v2", "v3", "v4"), ("v1", "v3", "v2", "v4"),
                                 ("v3", "v2", "v1", "v4"), ("v01", "v0", "v1", "v2")):
        project = fields+f"1000 u32 test(Map* {base}, u32 {pos})\n"
        result = run(exe, path, ["explain 1000"], project)[0]
        assert text(result).splitlines() == [
            f"{size} = {base}->length", f"if ({size} <= {pos}) return 0",
            f"{ptr} = {base}->cells", f"return u32({ptr}->high + {ptr}->low)"]


def mixed_rate(names, wrong=False):
    # GCC 14 -O2 integer leaf. Recreate its two record types and the five
    # entry locations, not a compiler-dependent ELF or a .debug_str dump.
    from test_native_debug import named_function, u32, with_elf
    code = bytes.fromhex("31 c0 3b 37 73 11 48 8b 4f 08 01 d6 8b 41 04 03 01 0f af 47 04 01 f0 c3")
    abbrev = bytes([
        1, 0x11, 1, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 0x13, 1, 3, 8, 0x0b, 11, 0, 0,
        4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0, 0,
        5, 0x0f, 0, 0x49, 19, 0, 0,
        6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0, 0,
        7, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0, 0])
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    integer, single, wide = (u32(len(info)+i) for i in (0, 3, 6))
    info += bytes.fromhex("02 04 07 02 04 04 02 08 04")

    def pointer(tag, size, fields):
        record = u32(len(info))
        info.extend(b"\x03"+tag+bytes([0, size]))
        for name, target, offset in fields:
            info.extend(b"\x04"+name+b"\0"+target+bytes([offset]))
        result = u32(len(info)+1)
        info.extend(b"\0\x05"+record)
        return result

    rate = pointer(b"Rate", 8, [(b"online", integer, 0), (b"counter", integer, 4)])
    lot = pointer(b"Lot", 16, [(b"seats", integer, 0), (b"trips", integer, 4), (b"rate", rate, 8)])
    info += b"\x06bill\0" + integer + struct.pack("<QI", 0x401020, len(code))
    for name, target, reg in zip(names.split(), [single, lot, wide, integer, integer],
                                 [0x61, 0x55, 0x61 if wrong else 0x62, 0x54, 0x51]):
        info += b"\x07"+name.encode()+b"\0"+target+bytes([1, reg])
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x448:0x460] = bytes(24)
    data[0x220:0x220+len(code)] = code
    return named_function(data, b"bill\0", len(code))


def check_mixed_rate(exe, root):
    path = root/"bill.so"
    for names, size, rate in (("v1 v2 v3 v4 bonus", "v5", "v6"),
                              ("v01 v0 V1 v1raw bonus", "v1", "v2"),
                              ("v32 v33 v4294967297 v1 bonus", "v2", "v3")):
        path.write_bytes(mixed_rate(names))
        fp, lot, wide, index, _ = names.split()
        brief, full, page, anchor, raw = run(exe, path, [
            "explain 1020", "explain detail=full 1020", "explain 1020 1 2", "asm @1 1", "asm func:1020"],
            "1020 receipt\n")
        assert f"DWARF u32 bill(f32 {fp}@xmm0, Lot* {lot}, f64 {wide}@xmm1, u32 {index}," in brief["scope"]
        expect = [f"{size} = {lot}->seats", f"if ({index} >= {size}) return 0", f"{rate} = {lot}->rate",
                  f"return u32(({rate}->counter + {rate}->online) * {lot}->trips + {index} + bonus)"]
        assert text(brief).splitlines() == expect, brief
        assert text(full).splitlines() == [s+";" for s in expect]
        assert text(page) == expect[2] and page["lines"][0]["rva"] == anchor["lines"][0]["rva"] == 0x1026
        # The child is loaded into RCX. The final factor still comes from RDI.
        assert text(anchor) == "mov rcx, [rdi+0x08]" and "imul eax, [rdi+0x04]" in text(raw)
    path.write_bytes(mixed_rate("v1 v2 v3 v4 bonus", wrong=True))
    raw = run(exe, path, ["explain 1020"])[0]
    assert "DWARF" not in raw["scope"] and "v1 = mem32[arg1]" in text(raw) and "v2 = mem64[arg1 + 8]" in text(raw)


def check_named(exe, root):
    check_mixed_rate(exe, root)
    check_read_names(exe, root)
    path = root/"charge.so"
    expected = ["fee = u32(units * 3)", "return u32(fee + units)"]
    for version, spans in ((4, None), (5, None), (5, [(7, 13)])):
        path.write_bytes(named_charge(version, intervals=spans))
        row, asm, full, raw, tail = run(
            exe, path, ["explain 1020 1", "asm @1 1", "explain detail=full 1020 40",
                        "asm func:1020 40", "explain 1020 1 1"])
        assert "DWARF u32 add_tax(u32 units)" in row["scope"]
        assert row["limited"] and text(row) == expected[0] and text(tail) == expected[1]
        assert row["lines"][0]["rva"] == asm["lines"][0]["rva"] == 0x1027
        assert text(asm) == "mov [rsp], eax"
        assert text(full).splitlines() == [s+";" for s in expected]
        assert "fee" not in text(raw) and "units" not in text(raw)

    def brief(**options):
        path.write_bytes(named_charge(**options))
        return text(run(exe, path, ["explain 1020 40"])[0])

    # A failed expression proof must not affect ordinary per-instruction
    # names, including the case where only one access is in scope.
    store_only = brief(intervals=[(7, 3)])
    read_only = brief(intervals=[(10, 10)])
    assert "mem32[&fee]=" in store_only and "eax=[rsp] + units" in store_only
    assert "mem32[rsp]=" in read_only and "eax=fee + units" in read_only
    for spans in ([(7, 6)], [(7, 3), (10, 10)]):
        out = brief(intervals=spans)
        assert "mem32[&fee]=" in out and "eax=fee + units" in out, out
    for spans in ([], [(7, 10), (9, 8)], [(4, 23)]):
        assert "fee" not in brief(intervals=spans)
    for issue in ("collision", "register", "duplicate", "nested", "overlap", "cfa",
                  "rewrite", "narrow", "call", "escape"):
        out = brief(issue=issue)
        assert "rsp" in out and "fee = " not in out and "local1" not in out, (issue, out)
        if issue in ("nested", "overlap", "cfa"):
            assert "fee" not in out, out
    assert "fee=units" in brief(issue="rewrite")
    assert "rdx=&fee" in brief(issue="escape")


def mixed_getter(win):
    # DWARF 5, (double, u32*, float). The pointer is in RDI on SysV,
    # RDX on Win64. Neither FP argument occupies a GPR in the expression.
    from test_native_debug import exported_pe, named_function, u32, with_elf
    abbrev = bytes([
        1, 0x11, 1, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 0x0f, 0, 0x49, 19, 0, 0,
        4, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, *([0x6e, 8] if win else []), 0, 0,
        5, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0, 0])
    op = "14" if win else "3c"
    body = bytes.fromhex(f"48 83 ec 08 48 89 {op} 24 48 8b 04 24 8b 00 48 83 c4 08 c3")
    va = 0x140001020 if win else 0x401020
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    scalar = u32(len(info))
    info += b"\x02\x04\x07"
    wide = u32(len(info))
    info += b"\x02\x08\x04"
    single = u32(len(info))
    info += b"\x02\x04\x04"
    ptr = u32(len(info))
    info += b"\x03" + scalar
    info += b"\x04total\0" + scalar + struct.pack("<QI", va, len(body))
    name = b"_Z5totaldPjf\0"
    if win:
        info += name
    info += b"\x05local1\0" + wide + b"\x01\x61"
    info += b"\x05order\0" + ptr + (b"\x01\x51" if win else b"\x01\x55")
    info += b"\x05local2\0" + single + (b"\x01\x63" if win else b"\x01\x62")
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if win:
        return exported_pe(info, abbrev, body, name)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x448:0x460] = bytes(24)
    data[0x220:0x220+len(body)] = body
    return named_function(data, b"total\0", len(body))


def check_spilled_read(exe, root):
    # Only matching whole-word spills are candidates.  A return-slot
    # diamond must prove the read occurs solely on the non-null path.
    path = root/"spilled.dll"
    entry = "55 48 83 ec 10 48 8d 6c 24 10 "
    leave = " 48 83 c4 10 5d c3"
    put = "48 89 4d f8 "
    load = "48 8b 45 f8 8b 40 24 "
    test = put+"48 83 7d f8 00 "
    join = test+"74 0c "+load+"89 45 f4 eb 07 31 c0 89 45 f4 eb 00 8b 45 f4"
    decl = "1010 u32 value(Page* p)\nPage+36 u32 cost\n"

    def pe(body, signature="", suffix=leave):
        data, ips = program([b"\xc3", bytes.fromhex(entry+body+suffix)])
        assert ips == [0x1000, 0x1010]
        path.write_bytes(data)
        return text(run(exe, path, ["explain 1010 80"], signature)[0])

    expected = "if (!arg1) return 0\nlocal1 = mem32[arg1 + 36]\nreturn u32(local1)"
    assert pe(put+load+"83 e0 3f") == expected.split("\n", 1)[1]+" & 63"
    assert pe(test+"74 09 "+load+"eb 02 31 c0") == expected
    assert pe(test+"75 04 31 c0 eb 07 "+load) == expected
    assert pe(join, decl) == "if (!p) return 0\nlocal1 = p->cost\nreturn u32(local1)"
    assert pe(join) == expected
    pages = run(exe, path, [command for i in range(3)
                            for command in (f"explain 1010 1 {i}", "asm @1 1")])
    for i, (ip, op) in enumerate(((0x1023, "jz"), (0x1029, "mov eax, [rax+0x24]"), (0x1040, "ret"))):
        part, raw = pages[2*i:2*i+2]
        assert part["lines"][0]["rva"] == raw["lines"][0]["rva"] == ip
        assert text(raw).startswith(op) and text(part) == expected.splitlines()[i]

    for bad in (join.replace("74 0c", "75 0c"),                # polarity reversed
                join.replace("7d f8", "7d f0"),                # unproven guard
                join.replace("31 c0 89 45", "31 c0 89 55"),    # other value in null arm
                join.replace("31 c0 89 45", "31 c0 88 45"),    # low byte only
                join.replace("f4", "f9"),                      # overlapping slots
                put+"45 85 c0 74 04 48 89 55 f8 "+load,         # two reaching inputs
                put+"48 8d 45 f8 48 89 02 "+load,               # address escapes
                put+"88 55 fc "+load, put+"89 11 "+load):       # partial / external write
        assert "local1 = " not in pe(bad)
    assert "local1 = " not in pe(join, decl.replace("Page*", "u32"))
    assert "local1 = " not in pe(join, suffix=leave.replace("c4 10", "c4 08"))

    # A label-only project keeps the mixed DWARF declaration. An explicit
    # integer prototype replaces it and must check *all* declared names.
    for win in (False, True):
        path = root/("mixed.dll" if win else "mixed.so")
        path.write_bytes(mixed_getter(win))
        row = run(exe, path, ["explain 1020"], "1020 stocked\n")[0]
        assert "project stocked" in row["scope"]
        assert f"DWARF u32 total(f64 local1@xmm0, u32* order, f32 local2@xmm{2 if win else 1})" in row["scope"]
        assert "[rsp]=order" in text(row) and "local1 =" not in text(row)
        args = "u64 tag, u32* order" if win else "u32* order"
        sig = f"u32 stocked({args}, u32 extra)"
        for name in ("local1", "local2", "count"):
            decl = sig.replace("extra", name)
            row = run(exe, path, ["explain 1020"], f"1020 {decl}\n")[0]
            assert "project "+decl in row["scope"] and "DWARF" not in row["scope"]
            assert ("local1 = mem32[order]" in text(row)) == (name == "count")
