"""Static GPR provenance across branches. The PE and ELF fixtures are not executed."""
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf_image
from test_native_query import image, program
from test_native_seh import invoice
from test_native_throw_flow import fixture as throw_image


def session(exe, path, *commands, compact=False, errors=()):
    mode = "--session" if compact else "--session=full"
    raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30,
                                  env=dict(os.environ, DFA_CACHE=str(path.parent/"cache")))
    answers = list(map(json.loads, raw.splitlines()))
    assert len(answers) == len(commands), answers
    assert [a["error"] for a in answers if "error" in a] == list(errors), answers
    return answers


def text(answer):
    return [row["text"] for row in answer["lines"]]


def after_body(exe, path, body, *commands):
    cold = session(exe, path, *commands)
    _, *warm = session(exe, path, body, *commands)
    assert cold == warm, (commands, cold, warm)
    return warm


def check_inputs(exe, path):
    join = " 45 85 c9 74 01 90 "  # Either skip the NOP or fall through.
    save = "53 48 89 cb "  # push rbx, mov rbx,rcx
    cases = {
        "saved": save+join+"48 89 d8 5b",
        # Each arm reassigns its input after copying it to RAX.
        "split": "85 c9 74 08 48 89 c8 48 89 d1 eb 06 48 89 d0 48 89 ca",
        "nested": save+"4c 8b 53 20 49 8b 42 08"+join+"5b",
        "base": save+"4c 8b 53 20"+join+"49 8b 42 08 5b",
        "shared": save+"85 d2 74 06 48 8b 43 08 eb 04 48 8b 43 18 5b",
        "also_writer": "48 89 c8 85 d2 74 04 48 8b 40 08",
        # The former RCX can be proved through a branch that changes RCX,
        # but a branch that changes RBX defeats this particular proof.
        "late": save+"85 d2 74 03 48 89 d1 48 8b 43 08"+join+"5b",
        "early": save+"85 d2 74 03 48 89 d3 48 8b 43 08"+join+"5b",
        "call": "53 48 83 ec 20 48 89 cb ff d0 48 8b 43 08"+join+"48 83 c4 20 5b",
        "volatile": "48 83 ec 28 ff d0 48 8b 41 08"+join+"48 83 c4 28",
        "implicit": "99 48 89 d0"+join,  # CDQ changes EDX.
        "select": "0f 45 ca 48 89 c8"+join,
        "indexed": "48 8d 04 d1"+join,
        "pointer": "55 48 89 cd 48 8b 45 08"+join+"5d",
        "frame": "55 48 89 e5 48 8b 45 10"+join+"5d",
        "cycle": "48 89 c8 85 d2 74 05 48 8b 40 08 90 ff ca 75 f7",
        "byte": "48 89 c8"+join,
        "partial": "48 89 c8 85 d2 74 02 b4 05",
        "unknown": "85 c9 74 03 48 89 c8",
        "budget": save+"90 "*134+"48 8b 43 08"+join+"5b",
    }
    parts = [bytes.fromhex(code+" c3") for code in cases.values()]
    data, starts = program(parts)
    path.write_bytes(data)
    start = dict(zip(cases, starts))
    end = {name: start[name]+len(part)-1 for name, part in zip(cases, parts)}
    commands = [f"origin {pc:x},rax" for pc in end.values()]
    answers = dict(zip(cases, session(exe, path, *commands)))

    assert text(answers["saved"]) == ["mov rax, rbx", "mov rbx, rcx ; entry rcx (Win64 arg1)"]
    assert text(answers["split"]) == ["mov rax, rcx ; entry rcx (Win64 arg1)",
                                      "mov rax, rdx ; entry rdx (Win64 arg2)"]
    ip = start["nested"]
    assert text(answers["nested"]) == [f"mov rax, [r10+0x08] ; base from +0x{ip+4:x}",
                                       f"input: mov r10, [rbx+0x20] ; base from +0x{ip+1:x}",
                                       "input: mov rbx, rcx ; entry rcx (Win64 arg1)"]
    assert text(answers["base"])[1].startswith("base: mov r10, [rbx+0x20] ; base from")
    assert text(answers["base"])[2].startswith("input: mov rbx, rcx")
    assert text(answers["also_writer"]) == ["mov rax, rcx ; entry rcx (Win64 arg1)",
                                            f"mov rax, [rax+0x08] ; base from +0x{start['also_writer']:x}"]
    for name in ("late", "pointer", "call"):
        assert "entry rcx (Win64 arg1)" in str(answers[name]), answers[name]
    assert "assumes Win64 callee-save" in answers["call"]["scope"]
    assert text(answers["budget"]) == [
        f"mov rax, [rbx+0x08] ; base from +0x{start['budget']+1:x}",
        "input: mov rbx, rcx ; entry rcx (Win64 arg1)"]
    assert [line["rva"] for line in answers["budget"]["lines"]] == [
        start["budget"]+4+134, start["budget"]+1]
    for name in ("early", "volatile", "implicit", "select", "indexed", "frame"):
        rows = text(answers[name])
        assert len(rows) == 1 and "entry " not in rows[0] and " from " not in rows[0], answers[name]
    # Only the first iteration takes RAX from RCX. A load on another
    # iteration has two possible bases, including its own previous result.
    assert text(answers["cycle"]) == ["mov rax, rcx ; entry rcx (Win64 arg1)", "mov rax, [rax+0x08]"]
    for name in ("partial", "unknown"):
        answer = answers[name]
        assert "additional sources unresolved" in answer["scope"] and "entry rcx" in str(answer), answer
    high, low, interior = session(exe, path, f"origin {end['byte']:x},ah",
                                  f"origin {end['partial']:x},al", commands[0]+" 64 0 1001")
    assert "entry ch (Win64 arg1)" in str(high) and "entry cl (Win64 arg1)" in str(low)
    assert "entry " not in str(interior) and len(interior["lines"]) == 2, interior

    # Two consumers share one input. Page through the evidence and open
    # the actual assignment. Changing page size must not change the proof.
    answer = answers["shared"]
    source = start["shared"]+1
    assert [x["rva"] for x in answer["lines"]] == [source+7, source+13, source]
    assert all(f"base from +0x{source:x}" in s for s in text(answer)[:2])
    query = f"origin {end['shared']:x},rax"
    for compact in (False, True):
        first, second, last, raw, again = session(exe, path, query+" 1", "next", "next", "asm @1 1",
                                                   query, compact=compact)
        assert first["next_skip"] == 1 and second["next_skip"] == 2 and not last["limited"]
        assert first["lines"]+second["lines"]+last["lines"] == again["lines"] == answer["lines"]
        assert raw["lines"][0]["rva"] == source and text(raw) == ["mov rbx, rcx"]


def check_edges(exe, path):
    # Three relative switch slots read different members of one saved object.
    data = image()
    code = bytes.fromhex("49 89 ca 83 fa 02 77 30 89 d2 4c 8d 1d")+struct.pack("<i", 0x2000-0x1011)
    code += bytes.fromhex("49 63 04 93 4c 01 d8 ff e0")
    data[0x200:0x300] = b"\xcc"*256
    data[0x200:0x200+len(code)] = code
    for i in range(3):
        p = 0x220+i*8
        data[p:p+6] = bytes([0x49, 0x8b, 0x42, 8+i*8, 0xeb, 0x240-p-6])
        struct.pack_into("<i", data, 0x400+4*i, p+0xe00-0x2000)
    data[0x238:0x23c] = bytes.fromhex("31 c0 eb 04")
    data[0x240] = 0xc3
    struct.pack_into("<II", data, 0x98+136, 0x2080, 12)
    struct.pack_into("<III", data, 0x480, 0x1000, 0x1041, 0)
    path.write_bytes(data)
    full, = session(exe, path, "origin 1040,rax")
    assert [x["rva"] for x in full["lines"]] == [0x1020, 0x1028, 0x1030, 0x1038, 0x1000]
    assert str(full).count("base from +0x1000") == 3 and str(full).count("entry rcx") == 1

    # Two cases now reach the same load. Walking the predecessor graph
    # must visit it once, while the selector must still accept both slots.
    last = data[0x408:0x40c]
    data[0x408:0x40c] = data[0x404:0x408]
    path.write_bytes(data)
    joined, guards, branch, _, first, second, again = after_body(
        exe, path, "explain detail=full 1000 7", "origin 1040,rax", "guards 1028", "branch 1006",
        "calls 1000", "explain detail=full 1018[1]", "explain detail=full 1018[2]", "origin 1040,rax")
    assert joined == again and [x["rva"] for x in joined["lines"]] == [0x1020, 0x1028, 0x1038, 0x1000]
    assert [x["rva"] for x in guards["lines"]] == [0x1018, 0x1006], guards
    assert text(guards)[0] == "case edx@+0x1003 [1..2]" and branch["lines"][1]["rva"] == 0x1003
    assert first == second and first["lines"][0]["rva"] == 0x1028
    _, _, same, gate = session(exe, path, "explain 1000", "calls 1000", "origin 1040,rax", "guards 1028")
    assert same == joined and gate == guards

    data[0x408:0x40c] = last
    data[0x206] = 0x72  # The guard no longer bounds the table.
    path.write_bytes(data)
    partial, = after_body(exe, path, "explain 1000", "origin 1040,rax")
    assert "partial: unresolved indirect jump" in partial["scope"] and "entry rcx" not in str(partial)

    # The saved input precedes the second runtime-function fragment.
    data = image()
    data[0x200:0x20e] = bytes.fromhex("53 48 89 cb 85 d2 74 01 90 48 89 d8 5b c3")
    struct.pack_into("<II", data, 0x98+136, 0x2020, 24)
    owner = (0x1000, 0x1004, 0x2060)
    struct.pack_into("<III", data, 0x420, *owner)
    struct.pack_into("<III", data, 0x42c, 0x1004, 0x100e, 0x2068)
    data[0x460:0x46c] = bytes.fromhex("01 01 01 00 01 30 00 00 21 00 00 00")
    struct.pack_into("<III", data, 0x46c, *owner)
    for valid in (True, False):
        if not valid:
            data[0x474] = 0x68  # The parent no longer matches.
        path.write_bytes(data)
        answer, = after_body(exe, path, "explain detail=full 1000", "origin 100d,rax")
        assert ("entry rcx" in str(answer)) == valid, answer

    # The branch can also replace RCX if the call can return.
    body = bytes.fromhex("48 83 ec 28 85 d2 74 08 48 89 d1 e8 80 00 00 00 48 89 c8 "
                         "45 85 c0 74 01 90 48 83 c4 28 c3")
    for name in ("_CxxThrowException", "lookup"):
        path.write_bytes(throw_image(body, name=name))
        answer, = after_body(exe, path, "explain 1040", "origin 105d,rax")
        assert ("entry rcx" in str(answer)) == (name == "_CxxThrowException"), answer

    # A normal SysV function and the ELF process entry use different labels.
    data = elf_image()
    data[0x200:0x20e] = bytes.fromhex("53 48 89 fb 85 f6 74 01 90 48 89 d8 5b c3")
    for p in (0x400, 0x500):
        struct.pack_into("<Q", data, p+24+16, 14)
    for startup in (True, False):
        if not startup:
            struct.pack_into("<Q", data, 24, 0)
        path.write_bytes(data)
        answer, = after_body(exe, path, "explain 1000", "origin 100d,rax")
        assert "entry rdi" in str(answer) and ("SysV integer arg1" in str(answer)) != startup, answer


def check_partial_paths(exe, path):
    # One edge ends in padding up to the next runtime entry. It cannot
    # supply a new local predecessor, even if the last call returns.
    for prefix, expected in (("b9 11000000", [0x1000]),
                             ("85c0 7407 b901000000 eb05 b902000000", [0x1004, 0x100b])):
        head = bytes.fromhex(prefix + " 85d2 7506")
        pc = 0x1000 + len(head)
        body = head + b"\xe8" + struct.pack("<i", 0x1020-pc-5) + b"\xc3\x90\x90"
        data, offsets = program([body, bytes.fromhex("4889c8c3")])
        assert offsets[1] == 0x1020
        data[0x200+len(body):0x220] = b"\x90" * (32-len(body))
        path.write_bytes(data)
        query = f"origin {pc:x},ecx"
        source, = after_body(exe, path, "explain entry", query)
        assert [x["rva"] for x in source["lines"]] == expected, source
        assert "extent ends at fall-through" in source["scope"], source
        # A real jump back through the gap invalidates the argument.
        data[0x200+len(body):0x202+len(body)] = bytes((0xeb, (pc-0x1000-len(body)-2) & 255))
        path.write_bytes(data)
        unknown, = session(exe, path, query)
        assert not unknown["lines"], unknown

    # A different arm has an unknown indirect exit. Only the direct edge
    # to the query is evidence, and cannot close the full function.
    data, _ = program([bytes.fromhex("4889d1 85c0 7402 ffe0 c3")])
    path.write_bytes(data)
    source, = after_body(exe, path, "explain entry", "origin 1009,rcx")
    assert source["lines"][0]["rva"] == 0x1000 and "via +0x1005" in source["scope"], source
    assert "partial: unresolved indirect jump" in source["scope"], source
    explicit, = session(exe, path, "origin 1009,rcx 12 0 1009")
    assert not explicit["lines"], explicit

    # The target is also the byte immediately after INT3. Its direct
    # predecessor proves just the taken edge, never a debugger resume.
    for definition, reg in (("4889d1", "rcx"), ("660fefc0", "xmm0")):
        value = bytes.fromhex(definition)
        path.write_bytes(program([value+bytes.fromhex("85c0 7401 cc c3")])[0])
        edge = 0x1000+len(value)+2
        command = f"origin {edge+3:x},{reg}"
        source, = after_body(exe, path, "explain entry", command)
        assert source["lines"][0]["rva"] == 0x1000 and f"via +0x{edge:x}" in source["scope"], source
        assert "partial: interrupt transfer" in source["scope"], source

    # Two direct writes survive an unrelated open exit. Check both a
    # diamond and a loop whose exit follows the join by one more block.
    for tail, writers in (("85d2 7407 b901000000 eb05 b902000000 c3", [0x100a, 0x1011]),
                          ("b901000000 ffca 7407 b902000000 ebf5 c3", [0x1006, 0x100f])):
        data, _ = program([bytes.fromhex("85f6 7502 ffe0 " + tail)])
        path.write_bytes(data)
        command = "origin 1016,ecx"
        first, second, all_rows = after_body(exe, path, "explain entry", command + " 1", command + " 1 1", command)
        assert first["limited"] and not second["limited"] and first["lines"] + second["lines"] == all_rows["lines"]
        assert [line["rva"] for line in all_rows["lines"]] == writers, all_rows
        assert all(line["text"].startswith("via +") for line in all_rows["lines"]), all_rows
        assert "known incoming edges" in all_rows["scope"] and "partial: unresolved indirect jump" in all_rows["scope"]
        # The second arm writes EDX instead. Do not claim that ECX has
        # just the remaining definition or infer an incoming argument.
        data[0x200 + writers[1] - 0x1000] = 0xba
        path.write_bytes(data)
        unresolved, = session(exe, path, command)
        assert not unresolved["lines"], unresolved


def check_leaf_loops(exe, path):
    caller = bytes.fromhex("b9 2a000000 ba 15000000 e8 01000000 c3")
    frame, done = "48 83 ec 28 ", " 48 83 c4 28 c3"
    loop = "85 d2 74 04 ff ca 75 fc "
    vector = "0f 29 34 24 0f 29 7c 24 10 " + loop + "0f 28 34 24 0f 28 7c 24 10"
    long_body = "f3 0f 58 c1 " * 72 + loop
    for code, preserved in (
            ("85d2 7404 ffca 75fc c3", True),
            ("85d2 7406 8801 ffca 75fa c3", True),   # writes through an argument
            (frame + vector + done, True),
            (frame + long_body + done, True),        # beyond the short linear scan
            (frame + long_body + "b1 01" + done, False),
            ("53 " + loop + "5b c3", True),
            ("53 " + loop + "59 c3", False),        # POP writes the tracked register
            (frame + loop + "48 8d 64 24 28 c3", True),
            (frame + loop + "89 54 24 24" + done, True),
            (frame + loop + "89 54 24 26" + done, False),  # straddles return address
            (frame + loop + "74 02 b5 01" + done, False),  # CH changed on one path
            (frame + loop + "74 04" + done, False),       # different depths at RET
            (frame + loop + "53 75 fd 5b" + done, False), # loop changes stack depth
            (frame + loop + "48 83 c4 30 53 c3", False),  # temporarily above entry RSP
            (frame + loop + "48 89 c4" + done, False),
            (frame + loop + "ff d0" + done, False),
            ("85d2 7406 fec1 ffca 75fa c3", False),  # CL is part of RCX
            ("85d2 7404 ffca 75fc 0f45ca c3", False),  # conditional write
            ("85d2 7404 ffca 75fd c3", False),       # overlapping stream
            ("85d2 7404 ffca 75fc ffe0", False),     # open exit
            ("85d2 7404 ffca 75fc 0f05 c3", False),  # opaque effect
            ("85d2 7407 880424 ffca 75f9 c3", False),  # writes to the return slot
            ("85d2 7404 ffca 75fc ffd0 c3", False)):  # nested call
        data, _ = program([caller, bytes.fromhex(code)])
        path.write_bytes(data)
        first, other, again = session(exe, path, "origin 100f,rcx", "origin 100f,rdx", "origin 100f,rcx")
        assert first == again and bool(first["lines"]) == preserved, (code, first)
        assert not other["lines"], (code, other)
        if preserved:
            assert first["lines"][0]["rva"] == 0x1000, first
            assert ("assuming normal return" in first["scope"]) == ("8801" in code), first
        # The helper is on one arm only. A cached mask must not leak
        # onto the other register or overwrite the other arm's evidence.
        gated = bytes.fromhex("b9 2a000000 85c0 7405 e802000000 c3")
        data, _ = program([gated, bytes.fromhex(code)])
        path.write_bytes(data)
        joined, = session(exe, path, "origin 100e,ecx")
        assert joined["lines"][0]["rva"] == 0x1000, joined
        assert ("additional sources unresolved" not in joined["scope"]) == preserved, (code, joined)


def check_call_entries(exe, path):
    # The taken arm clears EAX. The other path CALLs the branch itself,
    # bypassing XOR and arriving with different flags. An indirect entry
    # identified through LEA has the same effect. If both enter at XOR,
    # the local producer remains unconditional.
    for branch in ("7401", "7501"):
        for prefix, separate in (
                ("85d2 7406 e8 03000000 c3", True),
                ("85d2 740a 488d0505000000 ffd0 c3", True),
                ("85d2 7406 e8 01000000 c3", False),
                ("85d2 740a 488d0503000000 ffd0 c3", False),
                ("85d2 7406 e8 f7ffffff c3", False),  # ordinary recursion
                ("e8 00000000 58", False)):  # CALL to next instruction, POP
            body = bytes.fromhex(prefix + " 31c0 " + branch + " c3 c3")
            pc = 0x1000 + len(body) - 4
            path.write_bytes(program([body])[0])
            commands = (f"branch {pc:x}", f"guards {pc+3:x}", f"origin {pc:x},eax")
            flag, guards, source = after_body(exe, path, "explain entry", *commands)
            assert "xor eax, eax" in text(flag) and "xor eax, eax" in text(source)
            assert ("additional flag sources" in flag["scope"]) == separate, (prefix, flag)
            assert ("additional sources" in source["scope"]) == separate, (prefix, source)
            edge = next(line["text"] for line in guards["lines"] if line["rva"] == pc)
            if separate:
                assert "always taken" not in str(flag) and "never taken" not in str(flag), flag
                assert "fixed edge" not in edge and "impossible edge" not in edge, guards
                assert "other flag sources" in edge, edge
            else:
                assert ("always taken" if branch == "7401" else "never taken") in text(flag)[0], flag
                assert ("fixed edge" if branch == "7401" else "impossible edge") in edge, guards

    # Neither a condition on the predecessor, nor a constant used by
    # a local TEST, can constrain the path from the internal CALL.
    for middle in ("85c9 7503", "31c0 eb00 85c0"):
        code = "85d2 7406 e8 05000000 c3 " + middle + " 7401 c3 c3"
        body = bytes.fromhex(code)
        pc = 0x1000 + len(body) - 4
        path.write_bytes(program([body])[0])
        flag, guards = after_body(exe, path, "explain detail=full entry", f"branch {pc:x}", f"guards {pc+3:x}")
        assert "always taken" not in str(flag) and "never taken" not in str(flag), flag
        assert "fixed edge" not in str(guards) and "impossible edge" not in str(guards), guards


def check_history(exe, path):
    # Three independent guards precede the read. Interleave eight
    # different functions, then replace the oldest body and graph.
    body = bytes.fromhex("85 c9 74 0f 85 d2 74 0b 45 85 c0 74 06 48 8b 41 08 eb 03 48 89 d0 c3")
    data, starts = program([body]*10)
    path.write_bytes(data)
    prefix = []
    for i, ip in enumerate(starts):
        prefix += [("explain" if i % 2 else "explain detail=full")+f" {ip:x}", f"origin {ip+22:x},rax"]
    queries = ["branch 100b", "guards 100d 1", "next", "next", "asm @1 1", "origin 1016,rax",
               "origin 1016,rax 16 0 100d"]
    cold = session(exe, path, *queries)
    assert [a["lines"][0]["rva"] for a in cold[1:5]] == [0x100b, 0x1006, 0x1002, 0x1002]
    assert len(cold[5]["lines"]) == 2 and text(cold[6]) == ["mov rax, [rcx+0x08]"]
    for count in (8, 10):
        warm = session(exe, path, *prefix[:2*count], *queries)
        assert warm[1] == cold[5] and warm[-len(queries):] == cold

    # An interior byte is still an error. An explicit start equal to
    # the verified entry retains both arms, unlike the fragment above.
    _, _, error, origin, gate = session(
        exe, path, "explain 1000", "calls 1000", "origin 100e,rax", "origin 1016,rax 64 0 1000",
        "guards 100d 1 0 1000", errors=("address inside a decoded instruction; decoded +0x100d, +0x1011",))
    assert "error" in error and origin == cold[5] and gate == cold[1]

    # The first call is on the normal path. The second belongs to an
    # exception handler. A later shared return also has a normal path.
    path.write_bytes(invoice(flags=1))
    normal, handler, guards, shared, again = after_body(
        exe, path, "explain entry", "origin 100d,rcx", "origin 1020,rcx", "guards 1020",
        "origin 103b,rax", "origin 100d,rcx")
    assert normal == again and "entry rcx" in str(normal)
    assert "entry rcx" not in str(handler) and "exception entry" in handler["scope"]
    assert "exception entry" in guards["scope"] and "normal flow" in shared["scope"]

    # The primary owner includes its exceptional predecessors. A real
    # fragment still starts at the requested instruction inside the pad.
    sample=invoice(flags=1)
    sample[0x218:0x220]=bytes.fromhex("85d2 7409 4889d1 90")
    path.write_bytes(sample)
    for compact in (False,True):
        for query,where in (("branch 101a",0x1018),("guards 1020",0x101a),("origin 1020,rcx",0x101c)):
            anchor=query+" 32 0 1000"
            plain,=session(exe,path,query,compact=compact)
            pinned,_,after=session(exe,path,anchor,"explain 1000",anchor,compact=compact)
            assert plain==pinned==after,(plain,pinned,after)
            assert any(r["rva"]==where for r in pinned["lines"]),pinned
            assert "exception entry" in plain["scope"] and "entry rcx" not in str(plain),plain
        fragment,=session(exe,path,"origin 1020,rcx 32 0 101f",compact=compact)
        assert not any(r["rva"]==0x101c for r in fragment["lines"]),fragment

    # A normal branch in a protected region keeps the explicit owner's
    # protected range, even when the branch itself uses compact flags.
    sample[0x212:0x216]=bytes.fromhex("85d2 7418")
    path.write_bytes(sample)
    for compact in (False,True):
        normal,=session(exe,path,"branch 1014 32 0 1000",compact=compact)
        assert "normal flow" in normal["scope"] and "[+0x100d,+0x1018)" in normal["scope"],normal


def check_xmm_transfers(exe, path):
    # Ask at the integer use. A later XMM overwrite must not replace
    # the original input, or a partial GPR overwrite reopen that input.
    cases = (
        ("660f6ec1 660f7ec2 0f57c0", "rdx"),
        ("660f6ec1 f30f2dc0", "eax"),
        ("660f6ec1 c4e1fb2cc0", "rax"),
        ("660f6ec1 660f7ec2 b207", "edx"),
        ("85d27406 660f6ec1 eb04 660f6ec2 660f7ec0", "eax"),
        ("66480f7ec8", "rax"),
        ("ffd0 660f7ec0", "eax"),
        ("660f6ec1 f30f2c01", "eax"),
    )
    bodies = [bytes.fromhex(code+" c3") for code, _ in cases]
    data, starts = program(bodies)
    path.write_bytes(data)
    cmds = [f"origin {pc+len(body)-1:x},{reg}" for pc, body, (_, reg) in zip(starts, bodies, cases)]
    for compact in (False, True):
        copy, single, double, partial, arms, entry, call, memory = session(exe, path, *cmds, compact=compact)
        assert text(copy) == ["movd edx, xmm0", "movd xmm0, ecx", "value: entry ecx (Win64 arg1)"], copy
        assert copy["scope"].startswith("xmm0.lo32;") and single["scope"].startswith("xmm0.f32;")
        assert text(single)[1:] == text(copy)[1:]
        assert double["scope"].startswith("xmm0.f64;") and "xmm0[32..63] = 0" in str(double), double
        assert len(text(partial)) == 1 and "partial register write" in str(partial), partial
        assert text(arms)[0] == "movd eax, xmm0" and "entry ecx" in str(arms) and "entry edx" in str(arms), arms
        assert text(entry) == ["movq rax, xmm1", "entry xmm1.lo64"], entry
        assert "callee result unresolved" in call["scope"] and "xmm0.lo32 after call" in str(call), call
        assert text(memory) == ["cvttss2si eax, [rcx]"], memory
        first, last = session(exe, path, cmds[0]+" 2", "next", compact=compact)
        assert first["lines"]+last["lines"] == copy["lines"] and not last["limited"]


def check_cvtt_sources(exe, directory):
    # Generate small SysV ELF images using the existing fixture helper.
    # No assembler, compiler, installed library, or target execution required.
    cases = (
        ("legacy32", "66 0f 6e c7 f3 0f 2c c0 c3", "eax",
         [(4, "cvttss2si eax, xmm0"), (0, "movd xmm0, edi")], "xmm0.f32"),
        ("vex64", "66 48 0f 6e c7 c4 e1 fb 2c c0 c3", "rax",
         [(5, "vcvttsd2si rax, xmm0"), (0, "movq xmm0, rdi")], "xmm0.f64"),
        ("partial", "66 0f 6e c7 f3 0f 2c c0 b0 07 c3", "al",
         [(8, "mov al, 0x07")], None),
        ("new_xmm", "66 0f 6e c7 0f 57 c0 f3 0f 2c c0 c3", "eax",
         [(7, "cvttss2si eax, xmm0"), (4, "xorps xmm0, xmm0 ; xmm0.f32 = 0")], "xmm0.f32"),
        ("memory", "f3 0f 2c 07 c3", "eax",
         [(0, "cvttss2si eax, [rdi]")], None),
    )
    # Querying the conversion result must preserve both operands proved
    # at the conversion, including the arm that supplied each one.
    code = bytes.fromhex("85 d2 74 06 66 0f 6e c7 eb 04 66 0f 6e c6 f3 0f 2c c0 c3")
    data = elf_image(0)
    struct.pack_into("<Q", data, 24, 0)
    data[0x200:0x200+len(code)] = code
    for p in (0x400, 0x500):
        struct.pack_into("<Q", data, p+24+16, len(code))
    path = directory / "cvtt_join.so"
    path.write_bytes(data)
    for compact in (False, True):
        scalar, vector, *pages, end = session(
            exe, path, "origin 1012,eax", "origin 100e,xmm0.f32",
            "origin 1012,eax 1", *["next"]*5, compact=compact, errors=("no next page",))
        assert scalar["lines"] == [{"rva": 0x100e, "text": "cvttss2si eax, xmm0"}] + vector["lines"], scalar
        assert "control-flow join" in scalar["scope"] and not scalar["limited"], scalar
        assert "entry edi (SysV integer arg1)" in str(scalar) and "entry esi (SysV integer arg2)" in str(scalar)
        assert all(x["limited"] for x in pages[:-1]) and not pages[-1]["limited"]
        assert [p["lines"][0] for p in pages] == scalar["lines"] and end["error"] == "no next page"
        assert [(row["rva"], row["text"]) for row in vector["lines"] if "movd" in row["text"]] == [
            (0x1004, "via +0x1004: movd xmm0, edi"), (0x100a, "via +0x100a: movd xmm0, esi")], vector

    for name, encoding, reg, prefix, lane in cases:
        code = bytes.fromhex(encoding)
        data = elf_image(0)
        struct.pack_into("<Q", data, 24, 0)  # Symbol-owned, not process startup.
        data[0x200:0x200+len(code)] = code
        for p in (0x400, 0x500):
            struct.pack_into("<Q", data, p+24+16, len(code))
        path = directory / (name + ".so")
        path.write_bytes(data)
        command = f"origin {0x1000+len(code)-1:x},{reg}"
        for compact in (False, True):
            cold, = session(exe, path, command, compact=compact)
            _, _, warm = session(exe, path, "explain 1000", "asm 1000 8",
                                 command, compact=compact)
            rows = [(row["rva"]-0x1000, row["text"]) for row in cold["lines"]]
            assert cold == warm and not cold["limited"], (name, cold, warm)
            if name in ("legacy32", "vex64"):
                carrier = "edi" if name == "legacy32" else "rdi"
                prefix_expected = prefix + [(0, f"value: entry {carrier} (SysV integer arg1)")]
            else:
                prefix_expected = prefix
            assert rows == prefix_expected, (name, rows)
            if lane:
                assert cold["scope"].startswith(lane + ";"), (name, cold)
            else:
                assert cold["scope"] == "known predecessor path", (name, cold)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        check_inputs(exe, Path(tmp)/"inputs.dll")
        check_edges(exe, Path(tmp)/"transfers.bin")
        check_partial_paths(exe, Path(tmp)/"partial.dll")
        check_leaf_loops(exe, Path(tmp)/"leaf.dll")
        check_call_entries(exe, Path(tmp)/"entries.dll")
        check_history(exe, Path(tmp)/"history.dll")
        check_xmm_transfers(exe, Path(tmp)/"xmm.dll")
        check_cvtt_sources(exe, Path(tmp))
    print("[PASS] saved inputs and shared evidence across origin joins")
