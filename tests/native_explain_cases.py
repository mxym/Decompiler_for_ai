"""Known x64 function bodies, inspected as bytes through the public CLI."""
import json
import struct
import subprocess


def check_explain_cases(exe, directory, program):
    samples = {
        "update": "53 55 56 57 8b 01 83 c0 07 89 02 5f 5e 5d 5b c3",
        "alias": "8b 01 01 c0 89 02 c3",
        "jump_to_update": "75 02 8b 01 83 c0 07 89 02 c3",
        "call_to_update": "8b 01 83 c0 07 89 02 39 d2 e8 f4 ff ff ff c3",
        "guard": "85 c9 74 02 89 11 c3",
        "guard_side_entry": "75 04 85 c9 74 02 89 11 c3",
        "guard_live_flags": "85 c9 74 02 89 11 11 c0 c3",
        "forward_jump": "89 02 01 d0 eb 02 90 90 89 01 c3",
        "back_edge": "89 02 01 d0 eb 02 11 c8 eb fc",
        "shift_by_cl": "89 02 01 d0 d3 e2 11 c8 c3",
        "read_flags": "89 02 01 d0 9c 59 c3",
        "call_flags": "89 02 01 d0 ff d1 c3",
        "unknown_exit": "89 02 01 d0 ff e1",
        "unused_flags": "89 02 85 c9 83 39 01 c3",
        "zero_extend": "89 02 89 d2 c3",
        "padding": "89 02 90 0f 1f 00 f3 90 90 90 f3 0f 1e fa c3",
        "pad_target": "75 01 90 90 90 c3",
        "invalid_opcode": "89 02 0f b9 c0 31 c0 c3",
        "far_return": "89 c8 83 c0 01 cb",
        "min_store": "39 d1 0f 47 ca 41 89 08 c3",
        "min_side_entry": "75 02 39 d1 0f 47 ca 41 89 08 c3",
        "select_flags": "39 d1 0f 47 ca 11 d0 41 89 08 c3",
        "select_memory": "39 d1 0f 47 08 41 89 08 c3",
        "set_mask": "f7 c1 04 00 00 00 0f 95 02 c3",
        "set_flags": "39 d1 0f 92 c1 11 c0 41 89 08 c3",
        "unary": "8b 01 f7 d8 41 ff 00 89 02 c3",
        "single_pad": "89 02 0f 1f 44 00 00 89 01 c3",
        "rotate32": "89 c8 89 d1 d3 c0 c3",
        "funnel64": "48 89 c8 44 89 c1 48 0f ad d0 c3",
        "funnel16_mask": "66 89 c8 44 89 c1 83 e1 0f 66 0f ad d0 0f b7 c0 c3",
        "byte_only": "88 c8 c3",
        "byte_widened": "88 c8 0f b6 c0 c3",
        "byte_merge": "89 c8 88 d0 c3",
        "implicit_product": "89 d1 f7 e9 31 c9 c3",
        "signed_less": "31 c0 39 d1 0f 9c c0 c3",
        "signed_limit": "31 c0 81 f9 f3 01 00 00 0f 9f c0 c3",
        "signed_byte": "31 c0 80 f9 80 0f 9f c0 c3",
        "signed_mask": "31 c0 85 d1 0f 9c c0 c3",
        "signed_wide": "31 c0 89 c9 48 39 d1 0f 9c c0 c3",
        "extend_sign": "0f bf c1 c3",
        "shift_sign": "89 c8 c1 f8 08 c3",
        "stock": "89 d0 85 c9 0f 95 c2 85 c0 0f 9f c0 0f b6 c0 21 d0 c3",
        "stock_signed": "89 d0 85 c9 0f 9f c2 85 c0 0f 9f c0 0f b6 c0 21 d0 c3",
        "eligible": "83 fa 04 0f 9f c0 45 85 c0 0f 95 c2 21 c2 31 c0 83 f9 11 0f 9f c0 21 d0 c3",
        "range_check": "39 d1 0f 93 c2 31 c0 41 39 c8 0f 93 c0 21 d0 c3",
        "compare_signed": "31 c0 39 d1 0f 9c c2 0f 9f c0 0f b6 d2 29 d0 c3",
        "mixed_bool": "85 c9 0f 95 c0 85 d2 0f 95 c2 09 d0 31 c9 45 85 c0 0f 9f c1 21 c8 c3",
        "or_byte": "85 c9 0f 95 c0 85 d2 0f 95 c2 08 d0 0f b6 c0 c3",
        "or_high": "85 c9 0f 95 c0 85 d2 0f 95 c2 08 f0 0f b6 c0 c3",
        "set_dirty": "b8 00 01 00 00 85 c9 0f 95 c0 c3",
        "and_dirty": "85 c9 0f 95 c0 85 d2 0f 95 c2 21 d0 c3",
        "or_dirty": "31 c0 85 c9 0f 95 c0 85 d2 0f 95 c2 09 d0 c3",
        "or_flags": "85 c9 0f 95 c0 85 d2 0f 95 c2 09 d0 0f 94 c0 0f b6 c0 c3",
        "eager_bool": "44 8b 01 45 85 c0 0f 9f c1 31 c0 85 d2 0f 95 c0 21 c8 c3",
        "mask_not_bool": "31 c0 85 c9 0f 95 c0 21 d0 c3",
        "add_bool": "31 c0 85 c9 0f 95 c0 85 d2 0f 95 c2 0f b6 d2 01 d0 c3",
        "xor_bool": "31 c0 85 c9 0f 95 c0 85 d2 0f 95 c2 0f b6 d2 31 d0 c3",
        "tenths": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "percent": "0f af ca 48 69 c1 1f 85 eb 51 48 c1 e8 25 c3",
        "tenths_word": "0f b7 c1 69 c0 cd cc 00 00 c1 e8 13 c3",
        "tenths_mem": "ba cd cc cc cc 8b 01 48 0f af c2 48 c1 e8 23 c3",
        "tenths_widen": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 48 c1 e0 21 c3",
        "tenths_rhs": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 44 0f af c0 44 89 c0 c3",
        "near_reciprocal": "ba ce cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "product_overflow": "ba cd cc cc cc 48 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "product_low": "ba cd cc cc cc 89 c8 48 0f af c2 c1 e8 03 c3",
        "product_bound": "81 e2 cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "product_signed": "89 c8 48 69 c0 cd cc cc cc 48 c1 e8 23 c3",
        "product_sar": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 f8 23 c3",
        "signed_tenths": "48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 c8 c3",
        "signed_thirds": "48 63 c1 c1 f9 1f 48 69 c0 56 55 55 55 48 c1 e8 20 29 c8 c3",
        "signed_rounded": "83 c1 05 48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 c8 c3",
        "wrong_sign": "48 63 c1 c1 fa 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 d0 c3",
        "changed_input": "48 63 c1 83 c1 01 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 c8 c3",
        "exact_scale": "48 63 c1 c1 f9 1f 48 69 c0 00 00 00 40 48 c1 f8 20 29 c8 c3",
        "high_scale": "48 63 c1 c1 f9 1f 48 69 c0 68 66 66 66 48 c1 f8 22 29 c8 c3",
        "logical_high": "48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 e8 22 29 c8 c3",
        "wide_correction": "48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 48 29 c8 c3",
        "no_correction": "48 63 c1 48 69 c0 67 66 66 66 48 c1 f8 22 c3",
        "leaf": "89 c8 83 c0 01 c3",
    }
    bodies = {name: bytes.fromhex(text) for name, text in samples.items()}
    # Reach a modeled interrupt and span three rich-decoding windows.
    huge = bytes.fromhex("cd 2e") + b"\x90" * 8200 + bytes.fromhex("89 11 c3")
    image, starts = program([*bodies.values(), huge])
    path = directory / "explain bodies.exe"
    path.write_bytes(image)
    addr = dict(zip(samples, starts))
    huge_addr = starts[-1]

    def session(commands):
        out = subprocess.check_output([exe, path, "--session"], input=("\n".join(commands) + "\n").encode(), timeout=30)
        return [json.loads(line) for line in out.splitlines()]

    def query(name, *options):
        return json.loads(subprocess.check_output([exe, path, f"--explain={name:x}", "--json", *options], timeout=30))

    def content(answer):
        return "\n".join(line["text"] for line in answer["lines"])

    forced = dict(zip(samples, session([f"decompile {at:x}" for at in addr.values()]), strict=True))
    text = {name: content(ans) for name, ans in forced.items()}
    assert "eax = mem32[rcx] + 7;" in text["update"]
    # Unary IMUL consumes an implicit accumulator, not a two-operand update.
    assert "ecx = edx;\nedx:eax = smulwide(eax, ecx);" in text["implicit_product"]
    assert text["alias"].count("mem32[rcx]") == 1 and "eax += eax;" in text["alias"]
    for name in ("jump_to_update", "call_to_update"):
        assert "eax = mem32[rcx];" in text[name] and "eax += 7;" in text[name], text[name]
    assert text["guard"] == "if (ecx != 0) mem32[rcx] = edx;\nret();"
    assert "goto L" in text["guard_side_entry"] and "\nmem32[rcx] = edx;" in text["guard_side_entry"]
    assert "flags = test32" in text["guard_live_flags"] and "adc eax, eax" in text["guard_live_flags"]
    assert "eax += edx;" in text["forward_jump"] and "goto L" not in text["forward_jump"]
    for name in ("back_edge", "shift_by_cl", "read_flags", "call_flags", "unknown_exit"):
        assert "asm { add eax, edx }" in text[name], (name, text[name])
    assert "test32" not in text["unused_flags"] and "mem32[rcx]" in text["unused_flags"]
    assert "rdx = u32(edx);" in text["zero_extend"]
    assert "2 NOPs, 4 bytes" in text["padding"] and "2 NOPs, 2 bytes" in text["padding"]
    assert "pause" in text["padding"] and "endbr64" in text["padding"]
    assert f"L{addr['pad_target'] + 3:x}:" in text["pad_target"] and "2 NOPs" in text["pad_target"]
    assert "ud1" in text["invalid_opcode"] and "xor" not in text["invalid_opcode"]
    address = addr["invalid_opcode"] + 2
    raw, = session([f"asm {address:x} 4"])
    assert len(raw["lines"]) == 1 and raw["lines"][0]["rva"] == address and "ud1" in content(raw)
    batch, = session([f"function-asm {address:x},{address:x}"])
    for item in batch["functions"]:
        assert "ud1" in content(item["answer"]) and "xor" not in content(item["answer"])
    assert "return u32" not in text["far_return"] and "asm { ret" in text["far_return"]
    assert "arg1" in text["leaf"]
    assert "return (i32(arg1) < i32(arg2));" in text["signed_less"]
    assert "return (i32(arg1) > 499);" in text["signed_limit"]
    assert "return (i8(arg1) > -128);" in text["signed_byte"]
    assert "return (i32(arg1 & arg2) < 0);" in text["signed_mask"]
    assert "return (i64(u32(arg1)) < i64(arg2));" in text["signed_wide"]
    assert "return u32(i16(arg1));" in text["extend_sign"]
    assert "return u32(i32(arg1) >> 8);" in text["shift_sign"]
    # With arg1=0xffffffff and a positive cost, only the unsigned quantity passes.
    assert content(query(addr["stock"])) == "return i32(arg2) > 0 && u32(arg1) != 0"
    assert "return i32(arg2) > 0 && i32(arg1) > 0;" in text["stock_signed"]
    assert "return i32(arg1) > 17 && u32(arg3) != 0 && i32(arg2) > 4;" in text["eligible"]
    assert "return u32(arg3) >= u32(arg1) && u32(arg1) >= u32(arg2);" in text["range_check"]
    assert "return u32((i32(arg1) > i32(arg2)) - (i32(arg1) < i32(arg2)));" in text["compare_signed"]
    assert "return (u32(arg1) != 0 || u32(arg2) != 0) && i32(arg3) > 0;" in text["mixed_bool"]
    assert "return u32(arg1) != 0 || u32(arg2) != 0;" in text["or_byte"]
    # Unwritten high bits can affect both a wider result and its zero flag.
    for name in ("or_high", "set_dirty", "and_dirty", "or_dirty", "or_flags"):
        assert "return " not in text[name], (name, text[name])
    assert "return (u32(arg2) != 0) & (i32(mem32[arg1]) > 0);" in text["eager_bool"]
    assert "return (u32(arg1) != 0) & arg2;" in text["mask_not_bool"]
    assert "return (u32(arg1) != 0) + (u32(arg2) != 0);" in text["add_bool"]
    assert "return (u32(arg1) != 0) ^ (u32(arg2) != 0);" in text["xor_bool"]
    # Integer division rounds before any following product. The original
    # 32-bit multiplication wraps before the widened percentage calculation.
    assert "return u32(arg1) / 10;" in text["tenths"]
    assert "return u32(arg1 * arg2) / 100;" in text["percent"]
    assert "return u16(arg1) / 10;" in text["tenths_word"]
    assert "return u32(mem32[arg1]) / 10;" in text["tenths_mem"]
    assert "u64(u32(arg1) / 10) << 33" in text["tenths_widen"]
    assert "arg3 * (u32(arg1) / 10)" in text["tenths_rhs"]
    assert "return u32(i32(arg1) / 10);" in text["signed_tenths"]
    assert "return u32(i32(arg1) / 3);" in text["signed_thirds"]
    assert "return u32(i32(arg1 + 5) / 10);" in text["signed_rounded"]
    # The /3 proof reaches its upper bound at INT32_MIN. Conversely, an
    # exact 1/4 scale plus the sign correction returns 0 for -4, not -1.
    for name in ("near_reciprocal", "product_overflow", "product_low", "product_bound", "product_signed",
                 "product_sar", "wrong_sign", "changed_input", "exact_scale", "high_scale", "logical_high",
                 "wide_correction", "no_correction"):
        assert " * " in text[name] and " >> " in text[name] and " / " not in text[name], (name, text[name])
    compact = query(addr["tenths"])
    assert content(compact) == "return u32(arg1) / 10" and "assumes Win64 arguments" in compact["scope"]
    assert "return rotl32(arg1, arg2)" in text["rotate32"],text["rotate32"]
    assert "return fshr64(arg2, arg1, arg3)" in text["funnel64"],text["funnel64"]
    assert "return fshr16(" in text["funnel16_mask"] and "arg3" in text["funnel16_mask"],text["funnel16_mask"]
    assert "return " not in text["byte_only"] and "al = cl" in text["byte_only"],text["byte_only"]
    assert "return u8(arg1)" in text["byte_widened"],text["byte_widened"]
    assert all(part in text["byte_merge"] for part in ("return ", "arg1", "0xffffff00", "u8(arg2)")),text["byte_merge"]
    assert "ecx = min(u32(ecx), u32(edx));" in text["min_store"],text["min_store"]
    for name in ("min_side_entry","select_flags","select_memory"):
        assert "min(" not in text[name] and "cmovnbe " in text[name],(name,text[name])
    assert "mem8[rdx] = ((ecx & 4) != 0);" in text["set_mask"],text["set_mask"]
    assert "setb cl" in text["set_flags"] and "adc eax, eax" in text["set_flags"],text["set_flags"]
    assert "eax = -eax;" in text["unary"] and "mem32[r8]++;" in text["unary"],text["unary"]
    assert "nop" not in text["single_pad"] and "mem32[rcx]" in text["single_pad"],text["single_pad"]

    first, middle, last = (query(addr["update"], "--native-limit=2", f"--native-skip={n}") for n in (0, 2, 4))
    assert [first["next_skip"], middle["next_skip"], last["limited"]] == [2, 4, False]
    assert [a["lines"][0]["rva"] for a in (first, middle, last)] == [addr["update"], addr["update"] + 9, addr["update"] + 15]
    assert "\n".join(content(a) for a in (first, middle, last)) == content(query(addr["update"]))

    where = addr["guard_side_entry"] + 6
    labels = session([f"asm {where:x} 1", f"asm L{where:x}: 1", f"asm L{where:x} 1"])
    assert labels[0] == labels[1] == labels[2]
    a = query(huge_addr, "--native-limit=1")
    assert "interrupt transfer" in a["scope"] and "budget" not in a["scope"]
    assert a["next_skip"] == 1 and "resume_from" not in a
    page = query(huge_addr, "--native-limit=1", "--native-skip=1")
    assert "4095 NOPs" in content(page) and page["next_skip"] == 2
    assert "[rcx]=edx" in content(query(huge_addr))
    resume = f"0x{huge_addr+4097:x}"
    b = query(huge_addr, "--from=" + resume)
    assert int(b["resume_from"], 16) == huge_addr + 8193 and "4096 NOPs" in content(b)
    c = query(huge_addr, "--from=" + b["resume_from"])
    assert "fragment" in c["scope"] and "resume_from" not in c and "[rcx]=edx" in content(c)
    leaf = addr["leaf"]
    fragment = query(leaf, f"--from={leaf + 2:x}")
    assert "fragment" in fragment["scope"] and "arg1" not in content(fragment)
    commands = [f"explain {huge_addr:x} 1", f"explain {huge_addr:x} 12 0 {resume}",
                f"decompile {leaf:x}", f"explain {leaf:x} 12 0 {leaf + 2:x}", f"explain {leaf:x}",
                f"explain {huge_addr:x} 12 0 {b['resume_from']}", f"explain {huge_addr:x} 1"]
    assert session(commands) == [a, b, forced["leaf"], fragment, query(leaf), c, a]
    for bad in (leaf - 1, leaf + len(bodies["leaf"]), huge_addr):
        failure, = session([f"explain {leaf:x} 1 0 {bad:x}"])
        assert "error" in failure, failure

    # An arm beyond the rich window appears in ordinary pagination.
    arm = b"\x90" * 4200 + b"\xc3"
    fork = bytes.fromhex("0f 84") + struct.pack("<i", len(arm)) + arm + bytes.fromhex("89 11 c3")
    image, (start,) = program([fork])
    path.write_bytes(image)
    target = start + 6 + len(arm)
    fork_page = query(start)
    assert f"L{target:x}:" in content(fork_page) and "[rcx]=edx" in content(fork_page)
    assert "resume_from" not in fork_page and not fork_page["limited"]
    tail = content(query(start, f"--from=0x{target:x}"))
    assert "[rcx]=edx" in tail or "mov [rcx], edx" in tail, tail

    # Both arms join the same unique store. A page boundary falls inside
    # each long NOP run. Changing page size must preserve every logical row.
    arm = b"\x90" * 4400 + bytes.fromhex("c7 01 11 00 00 00")
    other = b"\x90" * 4200 + bytes.fromhex("c7 01 22 00 00 00")
    body = (b"\x0f\x84" + struct.pack("<i",len(arm)+5) + arm + b"\xe9" +
            struct.pack("<i",len(other)) + other + bytes.fromhex("c7 01 33 00 00 00 c3"))
    image, (start,) = program([body])
    path.write_bytes(image)
    for mode in ("explain","decompile"):
        full, = session([f"{mode} {start:x} 128"])
        lines = content(full).splitlines()
        assert not full["limited"] and all(sum("="+v in s.replace(" ","") for s in lines)==1 for v in ("17","34","51")), lines
        pages = session([f"{mode} {start:x} 2"] + ["next"]*((len(lines)-1)//2))
        assert [s for page in pages for s in content(page).splitlines()]==lines
        frag, = session([f"{mode} {start:x} 6 0 {start+6:x}"])
        assert "fragment" in frag["scope"] and "resume_from" in frag
    for query_mode in ("explain","decompile","branch","origin","guards"):
        where = f"{start:x},rcx" if query_mode=="origin" else f"{start:x}"
        bad, = session([f"{query_mode} {where} 1 0 {start+1:x}"])
        assert "inside a decoded instruction" in bad.get("error",""),bad

    # A gap in .pdata can leave the entry inferred even when the continuation
    # itself has a runtime entry. Every advertised resume point is usable.
    image, (start,) = program([b"\x90" * 4100 + bytes.fromhex("89 11 c3")])
    directory_raw, = struct.unpack_from("<I", image, 0x98 + 240 + 40 + 20)
    struct.pack_into("<I", image, directory_raw, start + 4096)
    path.write_bytes(image)
    inferred = query(start)
    assert "inferred extent" in inferred["scope"] and int(inferred["resume_from"], 16) == start + 4096
    continued = query(start, "--from=" + inferred["resume_from"])
    assert "fragment" in continued["scope"] and "resume_from" not in continued
    assert "[rcx]=edx" in content(continued) or "mov [rcx], edx" in content(continued)
    single, batch, cached = session(["function-asm entry 1 4095", "function-asm entry,entry 1 4095",
                                     "function-asm entry,entry 1 4095"])
    assert single["resume_from"] == inferred["resume_from"] and batch == cached
    assert all(item["answer"] == single for item in batch["functions"])
    # A return immediately before the next entry has no fall-through.
    image[0x200 + 4095] = 0xc3
    path.write_bytes(image)
    single, batch = session(["function-asm entry 1 4095", "function-asm entry,entry 1 4095"])
    assert content(single) == "ret" and "resume_from" not in single
    assert all(item["answer"] == single for item in batch["functions"])

    # At the full-graph limit, keep a usable instruction address in the JSON.
    budget = 1 << 20
    # A REX prefix changes which pointer the store uses. Reading its second
    # byte as an opcode also decodes cleanly, with a different destination.
    tail_code=bytes.fromhex("41 89 00")*10 + b"\xc3"
    image, (start,) = program([bytes.fromhex("89 11")*budget + tail_code + bytes.fromhex("41 89 01 90 c3")])
    path.write_bytes(image)
    tail=start+2*budget
    single=f"function-asm entry 4 {budget-4}"
    batch=f"function-asm entry,entry 4 {budget-4}"
    for commands in ([single,batch],[batch,batch,single]):
        for result in session(commands):
            for page in ([item["answer"] for item in result["functions"]] if "functions" in result else [result]):
                assert not page["limited"] and int(page["resume_from"],16)==tail and page["lines"][-1]["rva"]==tail-2
    for mode in ("explain","decompile"):
        first,last = session([f"{mode} {start:x} 1", f"{mode} {start:x} 3 0 {tail:x}"])
        assert "1048576" in first["scope"] and int(first["resume_from"],16)==tail and first["limited"]
        assert last["lines"][0]["rva"]==tail and "fragment" in last["scope"] and "resume_from" not in last
        where=tail+15
        bad,valid,again=session([f"{mode} {start:x} 2 0 {where+1:x}",f"{mode} {start:x} 2 0 {where:x}",
                                 f"{mode} {start:x} 2 0 {where+1:x}"])
        assert all("inside a decoded instruction" in x.get("error","") for x in (bad,again)),(bad,again)
        assert "r8" in content(valid) and "unverified" not in valid["scope"],valid
        # No path continues across RET. Neither decoding order nor repeating
        # a guess makes either of these conflicting interpretations verified.
        gap=tail+len(tail_code)
        guesses=session([f"{mode} {start:x} 2 0 {x:x}" for x in (gap+1,gap,gap+1)])
        assert all("starting instruction boundary unverified" in x.get("scope","") for x in guesses),guesses

    # A higher-priority executable mapping starts inside this function.
    # Decoding directly from the entry's span would silently read the NOPs.
    image, (start,) = program([bytes.fromhex("89 11") + b"\x90" * 12 + b"\xc3"])
    header = 0x98 + 240
    image[header + 40:header + 120] = image[header:header + 80]
    image[header:header + 40] = bytes(40)
    struct.pack_into("<H", image, 0x86, 3)
    overlay = bytes.fromhex("b8 2a 00 00 00 c3")
    struct.pack_into("<IIII", image, header + 8, len(overlay), start + 2, len(overlay), len(image))
    struct.pack_into("<I", image, header + 36, 0x60000020)
    image += overlay
    path.write_bytes(image)
    overlap, single, batch = session([f"decompile {start:x}", f"function-asm {start:x}", f"function-asm {start:x},{start:x}"])
    assert [item["answer"] for item in batch["functions"]] == [single, single]
    assert "eax = 42;" in content(overlap) and "NOPs" not in content(overlap), overlap

    # Each body saves/restores registers so the automatic view includes pseudo-C.
    cases = {
        "pointer": "48 8b 01 48 8b 40 10 48 89 02",
        "pointer32": "48 8b 01 8b 40 10 89 02",
        "address32": "48 8b 01 67 48 8b 40 10",
        "stack_pointer": "48 8b 21 48 8b 64 24 10",
        "index_alias": "48 8b 01 48 8b 44 00 08 48 89 02",
        "segments": "65 48 8b 01 64 48 8b 40 10 48 89 02",
        "copy": "8b 01 89 02 b8 2a 00 00 00",
        "consumed": "44 8b 01 44 01 c2 45 31 c0",
        "consumed_live": "44 8b 01 44 01 c2 44 89 01 45 31 c0",
        "consumed_flags": "44 8b 01 44 01 c2 11 d0 45 31 c0",
        "vectors": "0f 29 74 24 20 0f 29 7c 24 30 44 0f 29 44 24 40",
        "vector_gap": "0f 29 74 24 20 0f 29 7c 24 40",
        "vector_entry": "75 05 0f 29 74 24 20 0f 29 7c 24 30",
        "vector_fill": "0f 11 01 0f 11 41 10 0f 11 41 20 0f 11 41 30",
        "fill": "48 89 11 48 89 51 08 48 89 51 10 48 89 51 18",
        "zero": "c7 41 08 00000000 c7 41 04 00000000 c7 01 00000000",
        "different": "89 11 89 51 04 44 89 41 08",
        "side_entry": "75 02 89 11 89 51 04 89 51 08",
        "update_run": "83 c0 03 "*320,
        "fp_run": "f2 0f 58 c1 "*12,
        "changed": "83 c0 03 83 c0 03 83 c0 04",
        "read_run": "03 01 "*5,
        "still_read": "8b 01 89 02 01 c3 b8 2a 00 00 00",
        "partial_write": "8b 01 89 02 b0 2a",
        "call": "8b 01 89 02 ff d3 b8 2a 00 00 00",
        "address_read": "8b 01 89 02 8b 00 31 c0",
        "store_address": "48 8b 01 48 89 00 31 c0",
        "store_entry": "75 02 8b 01 89 02 31 c0",
        "byte_alias": "8a 21 88 22 8a d0 31 c0",
        "width": "c6 01 01 c7 02 02 00 00 00 0f b6 01",
        "update_width": "01 01 03 12 83 01 07",
        "select_byte": "44 3a 01 0f 44 c2",
        "select_word": "66 44 39 01 48 0f 44 c2",
        "select_dword": "44 3b 01 0f 44 c2",
        "mask": "85 01 74 02 89 11",
        "zero_mask": "85 01 75 02 89 11",
        "stack": "41 57 41 56 41 55 41 54 56 57 5f 5e 41 5c 41 5d 41 5e 41 5f",
        "and": "85 c9 74 07 83 3a 00 74 02 89 01",
        "three": "85 c9 74 0b 85 d2 74 07 83 3a 00 74 02 89 01",
        "block": "85 c9 74 05 89 01 89 51 04",
        "guard_rip": "85 c9 74 06 89 05 10 00 00 00",
        "long_chain": "85 c9 74 16 85 d2 74 12 85 c0 74 0e 85 db 74 0a 85 f6 74 06 85 ff 74 02 89 01",
        "cmp_sign": "39 d1 78 02 89 01",
        "parity": "85 c9 7b 02 89 01",
        "guard_asm": "85 c9 74 02 d1 c1",
        "or": "85 c9 74 05 85 d2 74 01 c3 89 01",
        "cmp_entry": "75 04 85 c9 74 07 83 3a 00 74 02 89 01",
        "block_entry": "75 06 85 c9 74 05 89 01 89 51 04",
        "flags": "85 c9 74 07 83 3a 00 74 02 89 01 11 c0",
        "numbers": "48 83 c0 f8 11 c8 c1 c0 05 81 e1 00 00 f0 ff 11 c8",
    }
    image, starts = program([bytes.fromhex("53 55 56 57 " + b + " 5f 5e 5d 5b c3") for b in cases.values()])
    path.write_bytes(image)
    addr = dict(zip(cases, starts))
    result = iter(session([f"{mode} {ip:x} 128" for ip in starts
                           for mode in ("explain", "decompile", "function-asm", "explain")]))
    auto, full, asm = {}, {}, {}
    for name in cases:
        first, explicit, raw, repeated = (next(result) for _ in range(4))
        assert first == repeated and first["scope"].startswith("pseudo-C"), (name, first)
        auto[name], full[name], asm[name] = map(content, (first, explicit, raw))

    assert "rax=[[rcx]+16]\n[rdx]=rax" in auto["pointer"]
    assert "rax = mem64[mem64[rcx]+16];\nmem64[rdx] = rax;" in full["pointer"]
    assert "eax=[[rcx]+16]" in auto["pointer32"]
    assert "rax=[rcx]\nrax=[u32(eax+16)]" in auto["address32"]
    assert "rsp=[rcx]\nrsp=[rsp+16]" in auto["stack_pointer"]
    assert "rax=[rcx]\nrax=[rax+rax+8]" in auto["index_alias"]
    assert "rax=[fs.base+([gs.base+(rcx)]+16)]" in auto["segments"]
    assert "mem32[rdx]=[rcx]\neax=42" in auto["copy"]
    assert "edx+=[rcx]\nr8d=0" in auto["consumed"] and "r8d=[rcx]" not in auto["consumed"]
    assert "r8d = mem32[rcx];\nedx += r8d;" in full["consumed"]
    assert "r8d=[rcx]\nedx+=r8d" in auto["consumed_live"] and "[rcx]=r8d" in auto["consumed_live"]
    assert "add edx, r8d" in auto["consumed_flags"] and "adc eax, edx" in auto["consumed_flags"]
    assert "movaps [rsp+32]..[rsp+64],xmm6..xmm8" in auto["vectors"]
    assert full["vectors"].count("asm { movaps ") == 3
    assert "xmm6..xmm7" not in auto["vector_gap"] and "xmm6..xmm7" not in auto["vector_entry"]
    assert "movups [rcx]..[rcx+48],xmm0" in auto["vector_fill"]
    assert "mem64[rcx]..[rcx+24]=rdx" in auto["fill"] and full["fill"].count(" = rdx;")==4
    assert "mem32[rcx+8]..[rcx]=0" in auto["zero"]
    assert all(".." not in auto[name] for name in ("different","side_entry"))
    assert "repeat 320 { eax+=3 }" in auto["update_run"]
    assert "repeat 12 { xmm0.f64+=xmm1.f64 }" in auto["fp_run"]
    assert "repeat" not in auto["changed"] and "repeat" not in auto["read_run"]
    for mode, name in (("explain", "vectors"), ("decompile", "vectors"), ("explain", "consumed")):
        ip = addr[name]
        first, second = session([f"{mode} {ip:x} 1 1", f"{mode} {ip:x} 1 2"])
        expected = auto[name] if mode == "explain" else full[name]
        assert [content(first), content(second)] == expected.splitlines()[1:3]
        assert first["lines"][0]["rva"] == ip + 4 and first["next_skip"] == 2
    for name in ("still_read", "partial_write", "call", "address_read"):
        assert "eax=[rcx]\n[rdx]=eax" in auto[name], (name, auto[name])
    assert "rax=[rcx]\n[rax]=rax" in auto["store_address"]
    assert f"eax=[rcx]\nL{addr['store_entry'] + 8:x}:\n[rdx]=eax" in auto["store_entry"]
    assert "ah=[rcx]\n[rdx]=ah" in auto["byte_alias"]
    assert "mem8[rcx]=1\nmem32[rdx]=2\neax=u8([rcx])" in auto["width"]
    assert "[rcx]+=eax\nedx+=[rdx]\nmem32[rcx]+=7" in auto["update_width"]
    assert "r8b == mem8[rcx]" in auto["select_byte"],auto["select_byte"]
    assert "mem16[rcx] == r8w" in auto["select_word"],auto["select_word"]
    assert "r8d == [rcx]" in auto["select_dword"],auto["select_dword"]
    assert "if ([rcx] & eax) [rcx]=edx" in auto["mask"]
    assert "if (!([rcx] & eax)) [rcx]=edx" in auto["zero_mask"]
    assert "r15..r12,rsi,rdi" in auto["stack"] and "r12..r15,rdi,rsi" in auto["stack"]
    assert "r15, r14, r13, r12" in full["stack"] and "r12, r13, r14, r15" in full["stack"]
    assert "if (ecx != 0 && mem32[rdx] != 0) mem32[rcx] = eax;" in full["and"]
    assert "if (ecx && edx && mem32[rdx]) [rcx]=eax" in auto["three"]
    assert "if (ecx) {\n  [rcx]=eax\n  [rcx+4]=edx\n}" in auto["block"]
    assert f"if (ecx) [image+0x{addr['guard_rip'] + 30:x}]=eax" in auto["guard_rip"]
    target = addr["long_chain"] + 30
    assert f"!ebx) goto L{target:x}\nif (esi && edi) [rcx]=eax\nL{target:x}:" in auto["long_chain"]
    assert "flags = cmp32(ecx, edx);\nif (SF) goto L" in full["cmp_sign"]
    assert "flags = test32(ecx, ecx);\nif (!PF) goto L" in full["parity"]
    assert "if (ecx) {\n  rol ecx, 1\n}" in auto["guard_asm"]
    target = addr["or"] + 13
    assert f"if (!ecx || !edx) goto L{target:x}\nret\nL{target:x}:" in auto["or"]
    assert " && " not in auto["cmp_entry"] and f"L{addr['cmp_entry'] + 10:x}:" in auto["cmp_entry"]
    assert "goto L" in auto["block_entry"] and " {" not in auto["block_entry"]
    assert auto["flags"].count("jz ") == 2 and "adc eax, eax" in auto["flags"]
    assert "add rax, -8" in auto["numbers"] and "and ecx, 0xfff00000" in auto["numbers"]
    assert "rol eax, 5" in auto["numbers"] and "rol eax, 0x05" in asm["numbers"]

    # A merged condition starts at its first comparison. The close brace
    # points to the join instruction, even when it begins a new page.
    first, brace, raw = session([f"explain {addr['and']:x} 1 1", f"explain {addr['block']:x} 1 4",
                                 f"asm {addr['and'] + 4:x} 4"])
    assert first["lines"][0]["rva"] == raw["lines"][0]["rva"] == addr["and"] + 4
    assert "test ecx, ecx" in content(raw)
    assert brace["lines"] == [{"rva": addr["block"] + 13, "text": "}"}]
