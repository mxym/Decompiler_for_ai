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
        "leaf": "89 c8 83 c0 01 c3",
    }
    bodies = [bytes.fromhex(text) for text in samples.values()]
    # Reach a modeled interrupt before the first budget, and exceed the
    # budget twice. Each reported resume point must advance to actual bytes.
    huge = bytes.fromhex("cd 2e") + b"\x90" * 8200 + bytes.fromhex("89 11 c3")
    image, starts = program([*bodies, huge])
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

    forced = session([f"decompile {at:x}" for at in addr.values()])
    text = {name: content(ans) for name, ans in zip(samples, forced)}
    assert "eax = mem32[rcx] + 7;" in text["update"]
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

    first, middle, last = (query(addr["update"], "--native-limit=2", f"--native-skip={n}") for n in (0, 2, 4))
    assert [first["next_skip"], middle["next_skip"], last["limited"]] == [2, 4, False]
    assert [a["lines"][0]["rva"] for a in (first, middle, last)] == [addr["update"], addr["update"] + 9, addr["update"] + 15]
    assert "\n".join(content(a) for a in (first, middle, last)) == content(query(addr["update"]))

    where = addr["guard_side_entry"] + 6
    labels = session([f"asm {where:x} 1", f"asm L{where:x}: 1", f"asm L{where:x} 1"])
    assert labels[0] == labels[1] == labels[2]
    a = query(huge_addr, "--native-limit=1")
    assert "interrupt transfer" in a["scope"] and "4096-instruction budget" in a["scope"]
    assert a["next_skip"] == 1 and int(a["resume_from"], 16) == huge_addr + 4097
    page = query(huge_addr, "--native-limit=1", "--native-skip=1")
    assert "4095 NOPs" in content(page) and page["resume_from"] == a["resume_from"]
    b = query(huge_addr, "--from=" + a["resume_from"])
    assert int(b["resume_from"], 16) == huge_addr + 8193 and "4096 NOPs" in content(b)
    c = query(huge_addr, "--from=" + b["resume_from"])
    assert "fragment" in c["scope"] and "resume_from" not in c and "mem32[rcx] = edx;" in content(c)
    leaf = addr["leaf"]
    fragment = query(leaf, f"--from={leaf + 2:x}")
    assert "fragment" in fragment["scope"] and "arg1" not in content(fragment)
    commands = [f"explain {huge_addr:x} 1", f"explain {huge_addr:x} 12 0 {a['resume_from']}",
                f"decompile {leaf:x}", f"explain {leaf:x} 12 0 {leaf + 2:x}", f"explain {leaf:x}",
                f"explain {huge_addr:x} 12 0 {b['resume_from']}", f"explain {huge_addr:x} 1"]
    assert session(commands) == [a, b, forced[-1], fragment, query(leaf), c, a]
    for bad in (leaf - 1, leaf + len(bodies[-1]), huge_addr):
        failure, = session([f"explain {leaf:x} 1 0 {bad:x}"])
        assert "error" in failure, failure

    # The second arm is still addressable when the instruction budget cuts
    # the first one short. The resume point describes one discovery path.
    arm = b"\x90" * 4200 + b"\xc3"
    fork = bytes.fromhex("0f 84") + struct.pack("<i", len(arm)) + arm + bytes.fromhex("89 11 c3")
    image, (start,) = program([fork])
    path.write_bytes(image)
    target = start + 6 + len(arm)
    fork_page = query(start)
    assert f"{target:x}" in content(fork_page) and "resume_from" in fork_page
    tail = content(query(start, f"--from=0x{target:x}"))
    assert "mem32[rcx] = edx;" in tail or "mov [rcx], edx" in tail, tail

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
    assert "mem32[rcx] = edx;" in content(continued) or "mov [rcx], edx" in content(continued)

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
    overlap, = session([f"decompile {start:x}"])
    assert "eax = 42;" in content(overlap) and "NOPs" not in content(overlap), overlap
