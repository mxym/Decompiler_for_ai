"""Proven access paths, call results and table expressions from x86-64 code."""
import json
import os
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_elf import framed
from test_native_elf import image as elf
from test_native_macho import image as macho
from test_native_query import image, program


def check_loaded_object(exe, root):
    path = root / "delegates.dll"
    project = root / "delegates.dfa"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))
    load = "48 8b 49 08 "
    fee = "8b 41 04 c3"

    def install(prefix=load, child=fee, jump=True, delta=0, suffix=""):
        body = bytes.fromhex(prefix)
        callee = bytes.fromhex(child)
        dst = 0x1010
        entry = dst + ((len(callee)+15) & ~15)
        site = entry + len(body)
        body += (b"\xe9" if jump else b"\xe8") + struct.pack("<i", dst+delta-site-5)
        if not jump:
            body += bytes.fromhex(suffix+" c3")
        blob, points = program([b"\xc3", callee, body])
        assert points == [0x1000, dst, entry]
        path.write_bytes(blob)
        return entry, site

    def read(*commands, typed=False):
        args = [exe, path, "--session-compact", "--gpu=off"]
        if typed:
            args.append("--project="+str(project))
        out = subprocess.check_output(args, env=env, input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, out.splitlines()))

    def fields(*args, **kwargs):
        entry, site = install(*args, **kwargs)
        answer, = read(f"fields {entry:x} 40")
        return [r["text"] for r in answer["lines"]], site

    for jump in (True, False):
        entry, site = install(jump=jump)
        body, whole, page, more, asm, repeated = read("explain 1020", "fields 1020", "fields 1020 1",
                                                     "next", "asm @1 1", "explain 1020")
        assert body == repeated and " via +" not in str(body), body
        assert whole["lines"] == page["lines"] + more["lines"], whole
        assert whole["lines"] == [{"rva": entry, "text": "arg1+0x8 read64"},
                                  {"rva": 0x1010, "text": "*(arg1+0x8)+0x4 read32 via +0x1024"}], whole
        assert "possible callee accesses" in whole["scope"] and asm["lines"][0]["rva"] == 0x1010, whole

    for code, prefix in [(load+"48 8b 49 10", "*(*(arg1+0x8)+0x10)+0x4"),
                         (load+"48 83 c1 08", "*(arg1+0x8)+0xc"),
                         (load+"48 89 4c 24 08 31 c9 48 8b 4c 24 08", "*(arg1+0x8)+0x4"),
                         ("48 85 c9 75 01 c3 "+load, "*(arg1+0x8)+0x4")]:
        lines, site = fields(code)
        assert lines[-1] == f"{prefix} read32 via +0x{site:x}", lines
    # The other input remains unrelated to the forwarded object.
    lines, site = fields("48 8b 51 08", "8b 41 0c 03 42 04 c3")
    assert lines == ["arg1+0x8 read64", "*(arg1+0x8)+0x4 read32 via +0x1024"], lines

    # Mixed origins, repeated loads, partial writes, indexed paths, extra
    # transfers and writes cannot establish a single forwarding expression.
    for code in [load+"b1 01", load+"48 89 ca", load+"0f 45 ca", "48 8b 4c d1 08",
                 "85 d2 74 06 "+load+"eb 04 48 8b 4a 08", "85 d2 74 06 "+load+"eb 04 "+load,
                 load+"8b 41 18", load+"89 41 04", load+"89 06", "ff d0 "+load, load+"ff d0",
                 load+"48 89 4c 24 08 c6 44 24 0f 00 48 8b 4c 24 08"]:
        lines, _ = fields(code)
        assert " via +" not in str(lines), (code, lines)
    for kwargs in [dict(child="90 "+fee, delta=1), dict(child="31 c9 "+fee), dict(child="90 "*400+fee),
                   dict(jump=False, suffix="ff d0")]:
        lines, _ = fields(**kwargs)
        assert lines == ["arg1+0x8 read64"], lines

    install()
    outer = "1020 u32 getFee(Order* order)\nOrder+8 Item* item\nItem+4 u32 price\n"
    project.write_text(outer + "1010 u32 read(Item* part)\n1010 ; from child\n")
    whole, body, again = read("fields getFee", "decompile getFee", "fields getFee", typed=True)
    assert whole == again and "order->item->price" in str(whole) and "from child" in str(whole), whole
    assert "order->item->price" not in str(body), body
    for text in [outer+"1010 u32 read(u32 key)\n", outer+"1010 u32 read(Other* part)\n",
                 outer.replace("Item* item", "u64 item")]:
        project.write_text(text)
        whole, = read("fields getFee", typed=True)
        assert len(whole["lines"]) == 1, whole


def check_object_inputs(exe, root):
    path = root / "balances.bin"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))

    def install(body):
        path.write_bytes(program([bytes.fromhex(body)])[0])

    def read(*commands):
        out = subprocess.check_output([exe, path, "--session-compact"], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, out.splitlines()))

    def body():
        answer, = read("decompile 1000 40")
        return "\n".join(row["text"] for row in answer["lines"])

    # The original RCX is dead when RBX supplies the other two addresses.
    start = "53 48 89 cb 8b 41 04 31 c9 03 43 08 "
    finish = " 89 43 0c 5b c3"
    install(start+finish)
    a, fields, again, page, raw = read("explain 1000", "fields 1000", "explain 1000",
                                       "explain 1000 1 2", "asm @1 1")
    f, b = read("fields 1000", "explain 1000")
    assert a == again == b and fields == f, (a, b, fields, f)
    assert "Win64 inputs" in a["scope"] and "[arg1+12]=eax" in str(a["lines"]), a
    assert page["lines"] == [{"rva": 0x1004, "text": "eax=[arg1+4]"}], page
    assert raw["lines"][0]["rva"] == 0x1004 and "rcx" in str(raw["lines"]), raw
    assert "mem32[arg1+8]" in body()
    view = json.loads(subprocess.check_output([exe, path, "--explain=entry", "--from=1001", "--json"],
                                              env=env, timeout=30))
    assert "fragment" in view["scope"] and "arg1" not in str(view["lines"]), view

    # Partial and implicit writes, disagreeing paths, a changed address
    # in the loop, and reloading another pointer all break the alias.
    for edit in ("b3 01", "b7 02", "66 bb 08 00", "89 d3", "48 8b 5b 10",
                 "85 d2 74 03 48 89 d3", "03 43 10 48 83 c3 04 ff ca 75 f5",
                 "48 89 5c 24 20 88 44 24 23 48 8b 5c 24 20"):
        install(start+edit+finish)
        text = body()
        assert "[arg1+8]" in text and "[rbx+12]" in text and "[arg1+12]" not in text, (edit, text)
        if edit.startswith("03 "):
            assert "[rbx+16]" in text, text
    install(start+"03 43 10 ff ca 75 f9"+finish)
    text = body()
    assert "[arg1+16]" in text and "[arg1+12]" in text, text
    for code, reg in (("48 89 ca 8b 41 04 03 42 08 99 8b 42 0c c3", "rdx"),
                      ("49 89 ca 8b 41 04 41 03 42 08 ff d0 41 8b 42 0c c3", "r10")):
        install(code)
        text = body()
        assert "[arg1+4]" in text and f"[{reg}+12]" in text and "[arg1+12]" not in text, text

    data = elf()
    code = bytes.fromhex("53 48 89 fb 8b 47 04 31 ff 03 43 08 5b c3")
    data[0x220:0x220+len(code)] = code
    for pos in (0x440, 0x540):
        struct.pack_into("<Q", data, pos, len(code))
    path.write_bytes(data)
    answer, = read("explain 1020")
    assert "SysV integer inputs" in answer["scope"] and "[arg1+8]" in str(answer["lines"]), answer


def check_home_inputs(exe, root):
    """Track actual Win64 argument stores through calls, joins and loops."""
    path = root / "home_inputs.dll"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))
    # Entry RSP - 72 after the allocation. RBP is entry RSP - 24.
    setup = "55 53 48 83 ec 38 48 8d 6c 24 30 "
    finish = "48 83 c4 38 5b 5d c3"
    save = "48 89 55 28 "
    restore = "48 8b 45 28 "
    other = "48 8b 44 24 58 "
    use = "8b 40 0c "
    branch = "85 c0 74 02 31 d2 "
    read = ["arg2+0xc read32"]
    cases = []

    def example(pre=save, post=branch, load=restore, expect=None, prefix=setup, suffix=finish):
        cases.append((prefix + pre, post + load + use + suffix, read if expect is None else expect))

    example()
    example(load=other)
    example(pre="48 89 54 24 58 ")
    example(pre="48 89 55 20 ", load="48 8b 45 20 ")  # source matters, not the slot number
    example(pre="48 89 55 28 48 89 4d 28 ", expect=["arg1+0xc read32"])
    example(post="c6 44 24 60 00 ")  # adjacent write
    # A saved entry pointer does not prove its object is disjoint from
    # incoming home storage. Use only the access before this write.
    example(post=restore + "89 48 04 ", expect=["arg2+0x4 write32"])
    example(prefix="55 48 89 e5 48 83 ec 20 ", pre="48 89 55 18 ",
            load="48 8b 44 24 38 ", suffix="48 83 c4 20 5d c3")
    example(prefix="48 89 54 24 10 48 83 ec 28 ", pre="",
            load="48 8b 44 24 38 ", suffix="48 83 c4 28 c3")
    example(post="85 c0 74 02 31 d2 eb 02 31 d2 ")
    example(post="", suffix="ff c9 75 f5 " + finish)  # back edge to reload
    example(post="", suffix="c6 45 2f 00 ff c9 75 f1 " + finish, expect=[])
    for post in (
            "c6 44 24 5f 01 ",               # last byte via RSP
            "66 c7 45 27 01 00 ",            # first byte via RBP
            "85 c0 74 04 c6 45 2f 00 ",      # one incoming edge clobbers the saved input
            "48 8d 55 28 ",                  # slot address escapes
            "49 89 e8 ",                     # frame base escapes
            "48 31 ed ",                     # changed RBP
            "48 83 ec 08 48 83 c4 08 ",      # dynamic stack
            "89 08 ",                        # unknown store
            "48 89 4c cd 28 "):              # indexed stack write
        example(post=post, expect=[])
    for load in ("48 8b 45 29 ", "8b 45 28 ", "48 8b 44 45 28 ", "67 48 8b 45 28 "):
        example(load=load, expect=[])
    for pre in ("", "89 55 28 ", "48 8d 4d 28 " + save, save + "66 89 4d 2c "):
        example(pre=pre, expect=[])
    example(prefix=setup.replace("ec 38", "ec 30"), expect=[])  # changed coordinates
    example(prefix="48 83 ec 18 ", pre="48 89 54 24 28 ", load="48 8b 44 24 28 ",
            suffix="48 83 c4 18 c3", expect=[])  # no outgoing shadow space

    def install(callee, items):
        bodies = [b"\xc3", bytes.fromhex(callee)]
        start = 0x1010
        for lead, tail, _ in items:
            start += (len(bodies[-1])+15) & ~15
            pre = bytes.fromhex(lead)
            disp = 0x1010 - start - len(pre) - 5
            bodies.append(pre + b"\xe8" + struct.pack("<i", disp) + bytes.fromhex(tail))
        blob, addresses = program(bodies)
        path.write_bytes(blob)
        return addresses[2:]

    def session(commands, *args):
        out = subprocess.check_output([exe, path, "--session", "--gpu=off", *args], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, out.splitlines()))

    addresses = install("31 c9 31 d2 c3", cases)
    answers = session([f"fields {address:x} 32" for address in addresses])
    assert len(answers) == len(cases)
    for (pre, tail, expected), row in zip(cases, answers):
        assert [x["text"] for x in row["lines"]] == expected, (pre, tail, row)
    labels = root / "homes.dfa"
    labels.write_text(f"{addresses[0]:x} u32 units(u32 code, Item* item)\nItem+12 u32 units\n")
    named, raw = session([f"fields {addresses[0]:x}", f"function-asm {addresses[0]:x}"], "--project="+str(labels))
    assert [x["text"] for x in named["lines"]] == ["item->units +0xc read32"], named
    assert "item->units" not in str(raw)

    # Private input copies can occupy space above the four outgoing
    # homes. The fifth argument can overlap the copy, so require a
    # checked leaf, including stores through a copy of its stack base.
    sub, add = "48 83 ec 48 ", "48 83 c4 48 c3"
    spill, load = "48 89 54 24 20 ", "48 8b 44 24 20 "
    bp_sub = "55 48 83 ec 50 48 8d 6c 24 50 "
    bp_add = "48 83 c4 50 5d c3"
    frame = bp_sub + "48 89 55 f0 "
    private = [
        (sub + spill, branch + load + use + add, read),
        (sub + spill + "89 d1 4c 89 44 24 28 ", branch + "48 8b 44 24 28 " + use + add, ["arg3+0xc read32"]),
        (sub + "49 89 d2 4c 89 54 24 20 ", branch + load + use + add, read),
        (sub + "48 89 ca " + spill, branch + load + use + add, ["arg1+0xc read32"]),
        (sub + "89 ca " + spill, branch + load + use + add, []),
        (sub + "b2 01 " + spill, branch + load + use + add, []),
        (frame, branch + "48 8b 45 f0 " + use + bp_add, read),
        (frame, "48 8b 44 24 40 " + use + bp_add, read),
        (bp_sub + "48 89 54 24 40 ", "48 8b 45 f0 " + use + bp_add, read),
        (sub + spill, "c6 44 24 28 01 " + load + use + add, read),
        (sub + spill, load + "49 89 c2 41 89 52 04 " + load + use + add, ["arg2+0x4 write32", *read]),
        (sub + spill, load + "89 50 04 ff c9 75 f4 " + load + use + add, ["arg2+0x4 write32", *read]),
        # The indexed write remains visible. It invalidates the subsequent reload.
        (sub + spill, load + "89 14 48 " + load + use + add, ["arg2[rcx*2]+0x0 write32"]),
        (sub + "48 89 54 24 18 ", "48 8b 44 24 18 " + use + add, []),
        (sub + "48 89 54 24 21 ", "48 8b 44 24 21 " + use + add, []),
        (frame, "c6 44 24 47 01 48 8b 45 f0 " + use + bp_add, []),
    ]
    for broken in (
            "85 c0 74 05 c6 44 24 27 00 ",  # one arm changes the final byte
            "48 8d 4c 24 20 ",             # address exposed
            load + "b0 01 89 10 ",         # partial pointer rewrite
            "48 8b 54 24 20 99 89 02 ",    # CDQ implicitly writes EDX
            load + "85 c9 74 02 31 c0 89 10 ",  # incoming values disagree
            load + "c6 44 24 20 01 ff c9 75 f2 "):  # loop changes the spill
        private.append((sub + spill, broken + load + use + add, []))
    for callee in ("89 4c 24 08 c3", "50 89 4c 24 04 6b 44 24 04 0d 59 c3",
                   "55 50 48 89 e5 89 4d 04 6b 45 04 0d 48 83 c4 08 5d c3"):
        addresses = install(callee, private)
        results = session([f"fields {at:x}" for at in addresses])
        assert len(results) == len(private)
        for (_, tail, want), result in zip(private, results):
            assert [v["text"] for v in result["lines"]] == want, (callee, tail, result)
    for callee in (
            "89 44 24 28 c3", "48 8d 44 24 28 89 08 c3", "c2 08 00",
            "85 c9 74 04 89 44 24 28 c3", "48 83 c4 08 c3", "ff e0", "48 89 cd c3",
            "55 48 89 0c 24 5d c3"):
        addresses = install(callee, private[:2])
        results = session([f"fields {at:x}" for at in addresses])
        assert len(results) == len(addresses)
        for result in results:
            assert not result["lines"], (callee, result)

    # A call can update one object and the caller can read another. Keep
    # local and forwarded evidence separate, including across pagination.
    address, = install("89 01 c3", [(setup+save, branch+restore+use+finish, None)])
    body, fields, first, second, again = session(
        [f"explain {address:x}", f"fields {address:x}", f"fields {address:x} 1", "next", f"explain {address:x}"])
    assert fields["lines"] == first["lines"] + second["lines"] and body == again
    assert [x["text"] for x in fields["lines"]] == read + ["arg1+0x0 write32 via +0x102f"], fields

    # A different field read after a call cannot affect which object the
    # helper received. Preserve both even if the latter read needs a reload.
    lead = "55 48 89 e5 48 83 ec 20 48 89 4d 10 48 8b 4a 28 "
    tail = "48 8b 45 10 8b 40 10 48 83 c4 20 5d c3"
    address, = install("8b 41 18 c3", [(lead, tail, None)])
    fields, = session([f"fields {address:x}"])
    assert [x["text"] for x in fields["lines"]] == [
        "arg2+0x28 read64", "arg1+0x10 read32", "*(arg2+0x28)+0x18 read32 via +0x1030"], fields


def check_first_slot_inputs(exe, root):
    """A spilled list head names only the node before the first replacement."""
    path = root / "first_slots.dll"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))
    sub, add = "48 83 ec 28 ", "48 83 c4 28 c3"
    save, load = "48 89 54 24 30 ", "48 8b 44 24 30 "
    value = load + "8b 40 0c "
    advance = load + "48 8b 40 18 48 89 44 24 30 "
    test = bytes.fromhex("48 83 7c 24 30 00")
    read = "arg2+0xc read32 (first pass)"
    link = "arg2+0x18 read64 (first pass)"
    cases = []

    def case(lead=save, body=value+advance, expect=(read, link), rotated=False, unwind=True):
        code = bytes.fromhex(sub+lead)
        block = bytes.fromhex(body)
        if rotated:
            # Execution starts at the test. The fallthrough from the body
            # to that test is the edge that would enter a second iteration.
            code += bytes((0xeb, len(block))) + block + test + b"\x75"
            code += struct.pack("b", -len(block)-len(test)-2)
        else:
            code += test + bytes((0x74, len(block)+2)) + block + b"\xeb"
            code += struct.pack("b", -len(block)-len(test)-4)
        cases.append((code + bytes.fromhex(add), expect, unwind))

    case()
    case(rotated=True)
    case(body=value+"89 41 04 "+advance, expect=("arg1+0x4 write32", read))
    # Already replaced before this read. The original object supplies only the link.
    case(body=advance+"eb 00 "+value, expect=(
        "arg2+0x18 read64 ptr (first pass)", "*(arg2+0x18)+0xc read32 (first pass)"))
    case(body=value+"c6 44 24 38 00 "+advance)
    case(body=value+"85 c0 74 05 48 89 4c 24 30 "+advance, expect=(read,))
    case(lead=save+"48 89 4c 24 30 ",
         expect=("arg1+0xc read32 (first pass)", "arg1+0x18 read64 (first pass)"))
    case(lead=save+"85 c0 74 05 "+save)
    case(body=value+"c6 44 24 37 00 "+advance, expect=(read,))
    case(lead=save+"89 41 04 ", expect=("arg1+0x4 write32",))
    case(unwind=False, expect=())
    for lead in (
            "",                                    # home never initialized
            "85 c0 74 05 "+save,                   # missing on one arm
            save+"85 c0 74 05 48 89 4c 24 30 ",    # conflicting inputs
            save+"85 c0 74 05 c6 44 24 37 00 ",    # one byte lost
            save+"48 8d 4c 24 30 ",                # exposed address
            save+"45 89 13 ",                      # unknown store
            save+"ff d0 ",                         # unknown call
            save+"85 c0 74 10 "):                  # independent entry at advance
        case(lead=lead, expect=())

    # Two jump-table arms and a default reach the same link load. A
    # one-byte overwrite on just the second arm must veto that reload.
    tag = "arg2+0x0 read32 (first pass)"
    dispatch = load + "8b 00 83 f8 01 77 22 48 8d 0d 00 00 00 00 48 63 04 81 48 01 c8 ff e0 "
    case(body=dispatch+value+"eb 08 "+load+"8b 40 10 "+advance,
         expect=(tag, read, "arg2+0x10 read32 (first pass)", link))
    case(body=dispatch+value+"eb 08 c6 44 24 37 00 90 90 90 "+advance, expect=(tag, read))
    data, addresses = program([b"\xc3"] + [code for code, _, _ in cases])
    pdata, length = struct.unpack_from("<II", data, 0x98+136)
    raw = len(data)-length
    data.extend(bytes.fromhex("01 04 01 00 04 42 00 00"))  # UWOP_ALLOC_SMALL 40
    for i, (_, _, unwind) in enumerate(cases, 1):
        if unwind:
            struct.pack_into("<I", data, raw+12*i+8, pdata+length)
    for i in (-2, -1):
        code, address = cases[i][0], addresses[i]
        table = pdata+len(data)-raw
        lea = address+code.index(bytes.fromhex("48 8d 0d"))
        struct.pack_into("<i", data, 0x200+lea-0x1000+3, table-lea-7)
        arm = address+code.index(bytes.fromhex(value))
        data.extend(struct.pack("<ii", arm-table, arm+10-table))
    for off in (8, 16):
        struct.pack_into("<I", data, 0x98+240+40+off, len(data)-raw)
    path.write_bytes(data)

    addr = addresses[1]
    queries = [f"fields {ip:x}" for ip in addresses[1:]]
    queries += [f"explain {addr:x}", f"fields {addr:x} 1", "next", f"explain {addr:x}"]
    out = subprocess.check_output([exe, path, "--session", "--gpu=off"], env=env,
                                  input=("\n".join(queries)+"\n").encode(), timeout=30)
    *rows, before, first, second, after = map(json.loads, out.splitlines())
    assert len(rows) == len(cases)
    for (code, expected, _), row in zip(cases, rows):
        assert tuple(x["text"] for x in row["lines"]) == expected, (code.hex(), row)
    assert [x["rva"] for x in rows[0]["lines"]] == [
        addr+cases[0][0].index(bytes.fromhex(op)) for op in ("8b 40 0c", "48 8b 40 18")]
    assert before == after and "first pass" not in str(before)
    assert first["lines"] + second["lines"] == rows[0]["lines"]


def check_slot_writes(exe, root):
    """A saved address and the pointer later written through it have distinct origins."""
    path = root / "slot_writes.dll"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))
    sub, add = "48 83 ec 48 ", "48 83 c4 48 c3"
    save, out = "48 89 4c 24 20 ", "48 8d 4c 24 20 "
    load, use = "48 8b 44 24 20 ", "8b 40 34 "
    put = "48 89 11 "
    read = "arg2+0x34 read32"
    cases = []

    def case(helper=put+"c3", lead=sub+save+out, tail=load+use+add, expected=read):
        cases.append((bytes.fromhex(helper), bytes.fromhex(lead), bytes.fromhex(tail), expected))

    # Stores to an output argument need no old contents. The caller may
    # have saved the old pointer in a home, a private copy, or nowhere.
    case()
    case(lead=sub+out)
    case(lead=sub+out+"48 89 54 24 20 ")
    case(lead=sub+save+out+"4c 89 c2 ", expected="arg3+0x34 read32")
    case(lead=sub+"48 89 4c 24 50 48 8d 44 24 50 48 89 c1 ", tail="48 8b 44 24 50 "+use+add)
    case(lead="56 48 83 ec 30 48 8d 74 24 28 48 89 0e 48 89 f1 ",
         tail="48 8b 06 "+use+"48 83 c4 30 5e c3")
    case(lead="55 56 48 83 ec 28 48 8d 6c 24 20 48 89 ee 48 89 0e 48 89 f1 ",
         tail="48 8b 06 "+use+"48 83 c4 28 5e 5d c3")
    case("55 48 83 ec 10 48 8d 6c 24 10 48 89 4d f8 48 89 55 f0 "
         "48 8b 4d f0 48 8b 45 f8 48 89 08 48 83 c4 10 5d c3")
    spills = "48 89 4c 24 08 48 89 54 24 10 "
    finish = "48 8b 44 24 08 48 8b 4c 24 10 48 89 08 c3"
    case(spills+finish)
    case(spills+"c6 44 24 17 00 "+finish, expected=None)  # last byte of source
    case(spills+"c6 44 24 0f 00 "+finish, expected=None)  # last byte of address

    # Apply byte intervals in execution order, including multiple output
    # arguments that denote the very same address.
    case(put+"c6 41 08 00 c3")
    case("c6 41 07 00 "+put+"c3")
    case(put+"4c 89 01 c3", expected="arg3+0x34 read32")
    case(put+"4d 89 08 c3", lead=sub+out+"4c 8d 44 24 20 ", expected="arg4+0x34 read32")
    case(put+"4c 89 41 08 c3", tail="48 8b 44 24 28 "+use+add, expected="arg3+0x34 read32")
    for bad in ("c6 41 07 00 ", "66 c7 41 ff 00 00 ", "4c 89 41 04 ", "48 89 01 ",
                "48 89 11 48 89 0a ", "48 89 0c 24 ", "48 89 4c 24 28 ", "f3 48 ab ",
                "48 83 ec 08 ", "48 89 e5 ", "48 31 f6 ", "ff d0 "):
        case(put+bad+"c3", expected=None)
    for helper in ("c3", "89 11 c3", "48 89 09 c3", "85 c0 74 03 "+put+"c3",
                   "48 89 d0 88 c8 48 89 01 c3", "65 "+put+"c3", "67 "+put+"c3",
                   put+"c2 08 00", put+"ff e0", put, "90 "*32+put+"c3"):
        case(helper, expected=None)

    # Use each predecessor, including the loop edge. Loss of an exact
    # identity still permits a fresh, independently proved full write.
    case(tail="85 c0 74 05 c6 44 24 28 00 "+load+use+add)
    case(tail="85 c0 74 05 c6 44 24 27 00 "+load+use+add, expected=None)
    case(tail=load+use+"ff ca 75 f4 "+add)
    case(tail=load+use+"c6 44 24 27 00 ff ca 75 ef "+add, expected=None)
    case(lead=sub+"85 c0 74 07 "+out+"eb 05 "+out)
    case(lead=sub+"85 c0 74 07 "+out+"eb 05 48 8d 4c 24 28 ", expected=None)
    case(lead=sub+"85 c0 74 03 4c 89 c2 "+out, expected=None)
    case(lead=sub+"85 c0 74 03 4c 89 c2 4c 89 ca "+out, expected="arg4+0x34 read32")
    for prefix in (save+out+"88 ca ", save+"99 "+out, save+out+"48 89 4c 24 38 ",
                   save+"48 8d 4c 24 18 ", save+"48 8d 4c 24 44 ", save+"67 "+out):
        case(lead=sub+prefix, expected=None)
    for stop in ("41 89 12 ", "ff d0 ", "48 83 ec 08 48 83 c4 08 ", "c6 44 24 20 00 "):
        case(tail=stop+load+use+add, expected=None)

    # Even without an output argument, a later save can cross the call
    # when the leaf is checked and both incoming copies agree.
    branch = "85 c0 74 05 "
    spill = "48 89 54 24 20 "
    case("31 d2 c3", lead=sub+"31 c0 "+spill+branch+spill)
    case("31 d2 c3", lead=sub+save+branch+spill, expected=None)
    case("31 d2 c3", lead=sub+branch+spill, expected=None)
    case("31 d2 c3", lead=sub+"48 89 d1 45 85 c0 48 0f 45 d1 "+spill)
    case("31 d2 c3", lead=sub+"45 85 c0 48 0f 45 d1 "+spill, expected=None)
    case("89 44 24 28 c3", lead=sub+"31 c0 "+spill, expected=None)

    # Model the last defining store independently for each of eight bytes.
    # RCX and R8 hold output addresses. RDX and R9 supply the stored bits.
    rng = random.Random(48247)
    cells = range(32, 64, 8)
    for _ in range(512):
        target = rng.choice(cells)
        bases = rng.choices(cells, k=2)
        pre = bytes.fromhex(sub+"48 89 4c 24")+bytes([target])
        pre += bytes.fromhex("48 8d 4c 24")+bytes([bases[0]])+bytes.fromhex("4c 8d 44 24")+bytes([bases[1]])
        helper = bytearray()
        definitions = [0]*8
        sources = [1]
        for j in range(1, rng.randint(2, 9)):
            size = rng.choice([1, 2, 4, 8, 8, 8])
            source, base = rng.choice([2, 4]), rng.randrange(2)
            at = rng.choice(cells) if size == 8 and rng.randrange(2) else rng.randint(32, 64-size)
            if size == 2:
                helper.append(0x66)
            rex = 0x40 | base | (4 if source == 4 else 0) | (8 if size == 8 else 0)
            modrm = (0x51 if source == 2 else 0x49) - base
            helper.extend([rex, 0x88 if size == 1 else 0x89, modrm, (at-bases[base]) % 256])
            sources.append(source)
            for byte in range(at, at+size):
                if target <= byte < target+8:
                    definitions[byte-target] = j
        want = f"arg{sources[definitions[0]]}+0x34 read32" if len(set(definitions)) == 1 else None
        tail = bytes.fromhex("48 8b 44 24")+bytes([target])+bytes.fromhex(use+add)
        cases.append((helper+b"\xc3", pre, tail, want))

    bodies = [b"\xc3"]
    for helper, lead, tail, _ in cases:
        offset = (len(helper)+15) & ~15
        caller = lead+b"\xe8"+struct.pack("<i", -offset-len(lead)-5)+tail
        bodies.extend((helper, caller))
    data, entries = program(bodies)
    path.write_bytes(data)
    entries = entries[2::2]

    def run(commands, *args):
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off", *args], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, raw.splitlines()))

    answers = run([f"fields {address:x}" for address in entries])
    assert len(answers) == len(cases)
    for i, ((_, _, _, expected), row) in enumerate(zip(cases, answers)):
        assert "error" not in row, (i, row)
        actual = [v["text"] for v in row["lines"] if "+0x34 read" in v["text"]]
        assert actual == ([expected] if expected else []), (i, cases[i], row)

    project = root / "updated_pointer.dfa"
    decl = "u32 update(Item* old, Item* replacement)\n"
    project.write_text(f"{entries[0]:x} {decl}Item+52 u32 count\n", encoding="ascii")
    ip = entries[0]
    small, full, raw, fields = run([f"explain {ip:x} 40", f"decompile {ip:x} 40",
                                   f"function-asm {ip:x} 40", f"fields {ip:x}"], "--project="+str(project))
    for answer in (small, full, fields):
        assert "replacement->count" in str(answer) and "old->count" not in str(answer), answer
    assert "replacement->count" not in str(raw)
    assert fields["lines"][0]["rva"] == ip + len(cases[0][1]) + 5 + len(bytes.fromhex(load))


def check_joined_bases(exe, root):
    """Keep each shared access conditional without inventing a definite base."""
    path = root / "shared.bin"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def ask(*commands, args=()):
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off", *args], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, raw.splitlines()))

    select = "48 89 c8 45 85 c0 74 03 48 89 d0 "
    use = "8b 40 10 c3"
    either = "one of {arg1, arg2}"
    read = either+"+0x10 read32"
    third = "45 85 c9 74 03 4c 89 c0 "
    fourth = "85 c9 74 03 4c 89 c8 "
    index = "42 8b 44 88 10 c3"
    cases = [
        (select+use, [read]),
        (select+"48 89 c1 48 83 c1 08 48 8d 41 0c 89 50 fc c3", [either+"+0x10 write32"]),
        (select+index, [either+"[r9*4]+0x10 read32"]),
        (select+"41 b9 03 00 00 00 "+index, [either+"+0x1c read32"]),
        (select+third+use, ["one of {arg1, arg2, arg3}+0x10 read32"]),
        (select+third+fourth+use, ["one of {arg1, arg2, arg3, arg4}+0x10 read32"]),
        (select+third+fourth+"85 d2 74 04 48 8d 41 20 "+use, []),  # no truncated set
        (select.replace("89 d0", "89 c8")+use, ["arg1+0x10 read32"]),
        (select.replace("89 d0", "89 c8")+third+use, ["one of {arg1, arg3}+0x10 read32"]),
        (select+third.replace("89 c0", "89 c8")+fourth+use, ["one of {arg1, arg2, arg4}+0x10 read32"]),
        ("48 89 c8 45 85 c0 74 04 48 8d 41 08 "+use, ["one of {arg1+0x10, arg1+0x18} read32"]),
        ("48 89 c8 45 85 c0 74 07 48 8d 82 ff ff ff 7f "+use, []),  # overflow on just one side
        ("48 89 c8 45 85 c0 74 02 89 d0 "+use, []),  # one 32-bit predecessor
        (select+"48 89 c2 99 8b 42 10 c3", []),  # implicit write
        (select+"48 89 c3 ff d0 8b 43 10 c3", []),  # no delegation or assumption across a call
        (select+"48 89 44 24 08 31 c0 48 8b 44 24 08 "+use, []),  # no spill inference
        (select+"8b 40 08 8b 40 10 c3", [either+"+0x8 read32"]),  # no 32-bit child
        (select+"85 d2 74 02 31 c0 "+use, []),  # another predecessor is unknown
        (select+"ff ca 75 fc "+use, []),  # real cycle
        ("e8 0b 00 00 00 "+select+use, []),  # another entry at the shared load
        (select+"0f 18 48 10 0f a3 50 10 c3", []),  # hints and a bit-string access
        (select+"62 f1 ff 09 6f 00 c3", []),  # masked read has no certain width
        (select+"48 8d 40 10 c3", []),
        (select+"48 89 c8 48 89 d0 8b 40 10 c3", ["arg2+0x10 read32"]),
    ]
    for stop in ("b4 01 ", "89 c0 ", "66 89 c8 ", "ff d3 ", "65 ", "67 ", "0f 05 "):
        cases.append((select+stop+use, []))
    link = select+"48 8b 40 08 "
    root_read = either+"+0x8 read64"
    for stop in ("b0 01 ", "89 c0 ", "ff d3 ", "65 ", "67 ",
                 "85 c9 74 00 ", "90 "*16):
        cases.append((link+stop+use, [root_read]))
    cases.append((link+"48 89 c2 99 8b 42 10 c3", [root_read]))  # implicit CDQ overwrite
    cases.append((link+"62 f1 ff 09 6f 00 c3", [root_read]))  # masked child
    cases.append(("45 85 c9 74 0f "+link+use, [root_read]))  # an edge bypasses the pointer load
    data, entries = program([bytes.fromhex(body) for body, _ in cases])
    path.write_bytes(data)
    answers = ask(*(f"fields {ip:x}" for ip in entries))
    assert len(answers) == len(cases)
    for (body, want), answer in zip(cases, answers):
        assert [v["text"] for v in answer["lines"]] == want, (body, want, answer)
    assert answers[0]["lines"][0]["rva"] == 0x100b and "conditional field accesses" in answers[0]["scope"]

    # A later write to the original slot separates the loaded values,
    # even though their paths and the eventual displacement are identical.
    same = "48 8b 41 08 45 85 c0 74 08 48 89 51 08 48 8b 41 08 8b 40 04 c3"
    other = "45 85 c0 74 06 48 8b 41 08 eb 04 48 8b 42 10 8b 40 04 c3"
    cases = [
        (same, [(0x1000, "arg1+0x8 read/write64 write@+1009"),
                (0x1011, "one of {load@+0x1000, load@+0x100d} *(arg1+0x8)+0x4 read32")]),
        (other, [(0x1005, "arg1+0x8 read64"), (0x100b, "arg2+0x10 read64"),
                 (0x100f, "one of {*(arg1+0x8) load@+0x1005, *(arg2+0x10) load@+0x100b}+0x4 read32")]),
        (link+use, [(0x100b, root_read), (0x100f, "*(one of {arg1, arg2}+0x8)+0x10 read32 load@+0x100b")]),
        (link+"48 89 c1 48 8d 51 08 42 89 44 8a 04 c3", [(0x100b, root_read),
            (0x1016, "*(one of {arg1, arg2}+0x8)[r9*4]+0xc write32 load@+0x100b")]),
        (link+"48 8b 40 04 "+use, [(0x100b, root_read),
            (0x100f, "*(one of {arg1, arg2}+0x8)+0x4 read64 load@+0x100b")]),  # only one more level
        (link+"83 48 04 01 c3", [(0x100b, root_read),
            (0x100f, "*(one of {arg1, arg2}+0x8)+0x4 read/write32 load@+0x100b")]),
    ]
    for body, expected in cases:
        path.write_bytes(program([bytes.fromhex(body)])[0])
        before, full, page, tail, asm, after = ask("explain entry", "fields entry", f"fields entry {len(expected)-1}",
                                                   "next", "asm @1 1", "explain entry")
        assert full["lines"] == page["lines"] + tail["lines"]
        assert [(v["rva"], v["text"]) for v in full["lines"]] == expected, full
        assert asm["lines"][0]["rva"] == expected[-1][0]
        assert before == after and "one of" not in str(after)
        assert ask("fields entry", "explain entry") == [full, before]

    # Both paths load the old pointer into RBX before overwriting its
    # slot. The child read belongs to that earlier load, even on its own page.
    replace = select+"48 8b 58 08 48 89 50 08 8b 43 10 c3"
    path.write_bytes(program([bytes.fromhex(replace)])[0])
    full, before, child, raw, again = ask("fields entry", "explain entry", "fields entry 1 1",
                                         "asm @1 1", "explain entry")
    assert sorted((v["rva"], v["text"]) for v in full["lines"]) == [
        (0x100b, root_read), (0x100f, either+"+0x8 write64"),
        (0x1013, "*(one of {arg1, arg2}+0x8)+0x10 read32 load@+0x100b")], full
    assert child["lines"] == full["lines"][1:2] and raw["lines"][0]["rva"] == 0x1013
    assert before == again and "[rax+8]=rdx" in str(before)

    # Keep the typed expression's two receivers. The new fields view
    # must not turn one of them into a definite typed field.
    layout = root / "branch.dfa"
    layout.write_text("1000 u32 inspect(Item* a, Item* b, u32 k)\nItem+16 u32 count\n", encoding="ascii")
    path.write_bytes(program([bytes.fromhex(select+use)])[0])
    before, fields, after = ask("explain entry", "fields entry", "explain entry", args=("--project="+str(layout),))
    assert before == after and not fields["lines"], (before, fields, after)
    assert "k == 0 ? a->count : b->count" in str(before), before

    # SysV origins use RDI/RSI. A CMOV samples the flags and memory at
    # its own address. A conditional branch names only the possible set.
    for body, expected in [
            ("85 d2 74 03 48 89 f7 8b 47 10 c3", [(0x1037, read)]),
            ("85 d2 75 04 8b 47 10 c3 48 89 f7 eb f7", [(0x1034, read)]),
            ("85 d2 48 0f 45 fe 8b 47 10 c3", [(0x1036, "(cmovnz@+0x1032 ? arg2+0x10 : arg1+0x10) read32")]),
            # GCC and Clang use either a jump over the inner selection
            # or two CMOVs. Each condition belongs to its own instruction.
            ("85 c9 74 0a 83 f9 01 48 0f 44 d6 48 89 d7 8b 47 10 c3",
             [(0x103e, "one of {arg1, arg2, arg3}+0x10 read32")]),
            ("83 f9 01 48 0f 45 f2 85 c9 48 0f 44 f7 8b 46 10 c3",
             [(0x103d, "(cmovz@+0x1039 ? arg1+0x10 : (cmovnz@+0x1033 ? arg3+0x10 : arg2+0x10)) read32")]),
            ("83 f9 01 48 0f 45 f2 89 f6 85 c9 48 0f 44 f7 8b 46 10 c3",
             [(0x103f, "(cmovz@+0x103b ? arg1+0x10 : unknown) read32")]),
            ("85 d2 48 0f 44 fe 48 8b 47 08 8b 40 10 c3", [(0x1036, "(cmovz@+0x1032 ? arg2+0x8 : arg1+0x8) read64"),
                (0x103a, "*(cmovz@+0x1032 ? arg2+0x8 : arg1+0x8)+0x10 read32 load@+0x1036")]),
            ("85 d2 48 0f 45 7e 18 8b 47 10 c3", [(0x1032, "arg2+0x18 read64"),
                (0x1037, "(cmovnz@+0x1032 ? *(arg2+0x18)+0x10 : arg1+0x10) read32")]),
            ("31 f6 85 d2 48 0f 45 fe 8b 47 10 c3", [(0x1038, "(cmovnz@+0x1034 ? unknown : arg1+0x10) read32")]),
            ("85 d2 48 0f 45 fe 89 ff 8b 47 10 c3", []),
            ("85 d2 74 02 89 f7 8b 47 10 c3", []),
            ("85 d2 74 03 48 89 f7 ff d0 8b 47 10 c3", [])]:
        data = framed()
        code = bytes.fromhex(body)
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        whole, = ask("fields 1030")
        body, warm, again = ask("explain 1030", "fields 1030", "explain 1030")
        assert whole == warm and body == again, (body, whole, warm)
        assert [(v["rva"], v["text"]) for v in whole["lines"]] == expected, (body, whole)
        if len(expected) == 1:
            assert "conditional field accesses" in whole["scope"], whole


def check_pointer_choices(exe, root):
    """A conditional move samples the flags before any later address calculation."""
    path = root / "pointer_choices.dll"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))
    select = "45 85 c0 48 0f 45 ca "
    use = "8b 41 10 c3"
    one = "arg1+0x10 read32"
    either = "(cmovnz@+0x{site:x} ? arg2+0x10 : arg1+0x10) "
    read = either+"read32"
    from_order = "45 85 c0 48 0f 45 51 08 8b 42 10 c3"
    from_stack = "45 85 c0 48 0f 45 4c 24 08 "+use
    cases = [
        (select+use, [read]),
        ("48 89 ca "+select+use, [one]),
        ("48 8d 51 08 48 83 c1 08 "+select+use, ["arg1+0x18 read32"]),
        ("31 d2 "+select+use, [read.replace("arg2+0x10", "unknown")]),
        (select+"48 89 c8 48 83 c0 0c 48 8d 50 08 89 42 fc c3", [either+"write32"]),
        (select+"48 83 41 10 01 c3", [either+"read/write64"]),
        (select+"42 8b 44 81 10 c3", [read.replace("+0x10", "[r8*4]+0x10")]),
        (select+"48 8b 41 10 8b 40 04 c3", [either+"read64", "*"+either.rstrip()+"+0x4 read32 load@+0x{load:x}"]),
        ("48 8b 51 08 "+select+use, ["arg1+0x8 read64", read.replace("arg2", "*(arg1+0x8)")]),
        ("48 8b 51 08 48 89 d1 "+select+use, ["arg1+0x8 read64 ptr", "*(arg1+0x8)+0x10 read32"]),
        ("48 8b 51 08 48 8b 49 08 "+select+use,
         ["arg1+0x8 read64", "(cmovnz@+0x{site:x} ? *(arg1+0x8)+0x10 load@+0x{a:x} : "
                             "*(arg1+0x8)+0x10 load@+0x{b:x}) read32"]),
        (select+"8b 41 10 8b 42 08 c3", ["arg2+0x8 read32", read]),
        (select.replace("48 0f", "0f")+use, []),   # 32-bit result
        (select.replace("45 ca", "45 d1")+"99 8b 42 10 c3", []),  # CDQ clobbers EDX
        ("45 85 c9 74 07 "+select+use, ["one of {{arg1, arg2}}+0x10 read32"]),  # CMOV can be bypassed
        (from_order, ["arg1+0x8 read64", "(cmovnz@+0x{site:x} ? *(arg1+0x8)+0x10 : arg2+0x10) read32"]),
        ("48 8b 51 08 "+from_order, ["arg1+0x8 read64", "(cmovnz@+0x{site:x} ? "
         "*(arg1+0x8)+0x10 load@+0x{site:x} : *(arg1+0x8)+0x10 load@+0x{a:x}) read32"]),
        (from_order.replace("8b 42", "4c 89 41 08 8b 42"),
         ["arg1+0x8 read/write64 write@+{write:x}", "(cmovnz@+0x{site:x} ? *(arg1+0x8)+0x10 : arg2+0x10) read32"]),
        ("31 d2 "+from_order, ["arg1+0x8 read64", "(cmovnz@+0x{site:x} ? *(arg1+0x8)+0x10 : unknown) read32"]),
        ("48 89 4c 24 08 "+from_stack, [one]),
        ("48 89 54 24 08 "+from_stack, [read]),
        ("48 89 54 24 08 85 c0 74 02 31 d2 "+from_stack, [read]),
        ("48 89 54 24 08 c6 44 24 0f 00 "+from_stack, [read.replace("arg2+0x10", "unknown")]),
        (from_order.replace("48 0f", "65 48 0f"), []),  # GS base
        (from_order.replace("48 0f", "67 48 0f"), []),  # 32-bit address
        (from_order.replace("48 0f", "0f"), ["arg1+0x8 read32"]),
    ]
    for stop in ("b1 01 ", "89 d1 ", "ff d0 ", "85 c0 74 00 ", "65 ", "67 ", "90 "*16):
        cases.append((select+stop+use, []))
    cases.append(("89 c9 45 85 c9 74 0a 48 89 d1 "+select+use, []))  # unknown on the bypass
    cases.append(("31 d2 "+select+"48 8b 41 10 8b 40 04 c3", [either.replace("arg2+0x10", "unknown")+"read64"]))
    cases.append((select+"41 b8 03 00 00 00 42 8b 44 81 04 c3", [read]))  # [rcx+3*4+4]
    cases.append((select+"41 b8 03 00 00 00 4a 8d 44 81 04 8b 00 c3", [read]))
    for op, condition in enumerate("o no b nb z nz be nbe s ns p np l nl le nle".split(), 0x40):
        cases.append((f"45 39 c8 48 0f {op:02x} ca "+use, [read.replace("cmovnz", "cmov"+condition)]))
        cases.append(("48 89 54 24 08 "+from_stack.replace("45 4c", f"{op:02x} 4c"),
                      [read.replace("cmovnz", "cmov"+condition)]))
    bodies = [bytes.fromhex(code) for code, _ in cases]
    data, addresses = program([b"\xc3", *bodies])
    addresses = addresses[1:]
    path.write_bytes(data)

    def run(commands, *args):
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off", *args], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, raw.splitlines()))

    results = run([f"fields {ip:x}" for ip in addresses])
    assert len(results) == len(cases)
    for (_, expected), body, ip, row in zip(cases, bodies, addresses, results):
        at = ip+body.find(bytes.fromhex("48 0f"))
        want = [s.format(site=at, a=ip, b=ip+4, write=ip+8, load=at+4) for s in expected]
        assert [v["text"] for v in row["lines"]] == want, (body.hex(), want, row)
    assert "conditional field accesses" in results[0]["scope"], results[0]
    assert results[0]["lines"][0]["rva"] == addresses[0]+len(bytes.fromhex(select))
    ip = addresses[11]
    body, first, rest, same, again = run([f"explain {ip:x}", f"fields {ip:x} 1", "next",
                                         f"explain {ip:x}", f"fields {ip:x}"])
    assert body == same and first["lines"] + rest["lines"] == again["lines"] == results[11]["lines"]
    types = root / "choices.dfa"
    types.write_text("Item+16 u32 count\n"+"".join(
        f"{ip:x} u32 inspect{i}(Item* a, Item* b, u32 key)\n" for i, ip in enumerate(addresses[:2])))
    conditional, exact = run([f"fields {ip:x}" for ip in addresses[:2]], "--project="+str(types))
    assert not conditional["lines"] and [v["text"] for v in exact["lines"]] == ["a->count +0x10 read32"]

    # The RIP-relative alternative is a value loaded at the CMOV. Vary
    # both the bytes and the mapping and never promote it to an address.
    for target, value, mode in ((0x2018, 0, "mapped"), (0x2018, 0x140001000, "mapped"),
                                (0x2018, None, "mapped"), (0x2018, 1, "overlap"),
                                (0x2018, 2, "unreadable"), (0x2019, 1, "short"), (0x3000, 0, "outside")):
        load = bytes.fromhex("45 85 c0 48 0f 45 0d")+struct.pack("<i", target-0x101b)
        data, _ = program([b"\xc3", load+bytes.fromhex(use)])
        section = 0x98+240+40
        struct.pack_into("<I", data, section+8, 32)
        if value is not None:
            data.extend(struct.pack("<Q", value))
            struct.pack_into("<I", data, section+16, 32)
        struct.pack_into("<I", data, section+36, 0x80000040 if mode == "unreadable" else 0xc0000040)
        if mode == "overlap":
            struct.pack_into("<H", data, 0x86, 3)
            struct.pack_into("<8sII20xI", data, section+40, b".bss", 8, target, 0xc0000080)
        path.write_bytes(data)
        row, = run(["fields 1010"])
        source = "*(image+0x2018)+0x10" if mode == "mapped" else "unknown"
        assert [v["text"] for v in row["lines"]] == [read.format(site=0x1013).replace("arg2+0x10", source)], (mode, row)


def check_bound_helpers(exe, root):
    path = root / "delegates64.dll"
    env = dict(os.environ, DFA_CACHE=str(root/"cache"))

    def write(bodies, leaves, framed=False, info=1):
        data, addresses = program(bodies)
        pdata, length = struct.unpack_from("<II", data, 0x98+136)
        raw = len(data)-length
        # Leaf metadata and an optional caller with PUSH/ALLOC.
        data.extend(bytes((info, 0, 0, 0, 1, 5, 2, 0, 5, 0x32, 1, 0x30)))
        section = 0x98+240+40
        for off in (8, 16):
            struct.pack_into("<I", data, section+off, length+12)
        for i in leaves:
            struct.pack_into("<I", data, raw+12*i+8, pdata+length)
        if framed:
            struct.pack_into("<I", data, raw+length-4, pdata+length+4)
        path.write_bytes(data)
        return addresses

    # After an incoming object store, reloading a saved argument from
    # a home slot has an alias condition. Keep it out of unconditional
    # reads, names and calls. Real overlap and address escape still win.
    save = "48 89 4c 24 08 "
    reload = "48 8b 44 24 08 "
    store = reload + "89 50 04 "
    use = reload + "8b 40 10 c3"
    write4, read16 = "arg1+0x4 write32", "arg1+0x10 read32 (if saved args intact)"
    cases = [
        (save + store + use, [write4, read16]),
        (save + store + reload + "8b 40 04 c3", [write4, "arg1+0x4 read32 (if saved args intact)"]),
        (save + "85 d2 74 08 " + store + use, [write4, read16]),
        (save + store + "c6 44 24 10 00 " + use, [write4, read16]),
        (save + store + "ff ca 75 f4 c3", [write4 + " (if saved args intact)"]),
    ]
    for stop in ("c6 44 24 0f 00 ", "85 d2 74 05 c6 44 24 08 00 ", "48 8d 54 24 08 ",
                 "45 89 13 ", "48 83 ec 08 48 83 c4 08 "):
        cases.append((save + store + stop + use, [write4]))
    bodies = [b"\xc3"] + [bytes.fromhex(b) for b, _ in cases]
    addresses = write(bodies, range(1, len(bodies)))[1:]

    def query(*commands):
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off"], env=env,
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return list(map(json.loads, raw.splitlines()))

    answers = query(*(f"fields {address:x}" for address in addresses))
    assert len(answers) == len(cases)
    for (_, expected), row in zip(cases, answers):
        assert [v["text"] for v in row["lines"]] == expected, (expected, row)
    assert "conditional field accesses" in answers[4]["scope"], answers[4]
    addr = addresses[0]
    body, first, rest, again = query(f"explain {addr:x}", f"fields {addr:x} 1", "next", f"explain {addr:x}")
    assert first["lines"] + rest["lines"] == answers[0]["lines"] and body == again, (body, first, rest, again)
    assert "if saved" not in str(body)
    for info in (0, 7):
        write(bodies[:2], [1], info=info)
        row, = query(f"fields {addr:x}")
        assert [v["text"] for v in row["lines"]] == [write4], row

    # An exact helper output can still be invalidated before its second
    # use. The ordinary pass must never reuse the old argument in this slot.
    lead = bytes.fromhex("53 48 83 ec 20 48 89 4c 24 30 48 8d 4c 24 30")
    tail = bytes.fromhex("48 8b 44 24 30 89 48 04 48 8b 44 24 30 8b 40 10 48 83 c4 20 5b c3")
    caller = lead + b"\xe8" + struct.pack("<i", -16-len(lead)-5) + tail
    addr = write([b"\xc3", bytes.fromhex("48 89 11 c3"), caller], [1], framed=True)[-1]
    rows, first, rest = query(f"fields {addr:x}", f"fields {addr:x} 1", "next")
    assert [v["text"] for v in rows["lines"]] == [
        "arg2+0x4 write32", "arg2+0x10 read32 (if saved args intact)"], rows
    assert first["lines"] + rest["lines"] == rows["lines"]

    # Warming a callee summary must not promote a speculative row ahead
    # of another helper's unconditional access, even for a new caller.
    helpers = bodies[:2] + [bytes.fromhex("8b 41 18 c3")]
    _, (_, a, b, pc) = program(helpers + [b"\xc3"])
    for _ in range(2):
        caller = bytearray.fromhex("53 48 83 ec 20 48 89 cb")
        for dest in (a, b):
            caller.extend(bytes.fromhex("48 89 d9 e8"))
            caller.extend(struct.pack("<i", dest-pc-len(caller)-4))
        caller.extend(bytes.fromhex("48 83 c4 20 5b c3"))
        pc += (len(caller)+15) & ~15
        helpers.append(caller)
    callers = write(helpers, (1, 2))[-2:]
    results = query(*(f"fields {address:x}" for address in callers))
    assert len(results) == 2
    for row in results:
        assert [v["text"].split(" via ")[0] for v in row["lines"]] == [
            write4, "arg1+0x18 read32", read16], row

    def check(sizes, caller_info=True, callee_info=1):
        bodies = [b"\xc3"]
        for i, size in enumerate(sizes):
            bodies.append(b"\x90"*size + bytes((0x8b, 0x41, 4*i, 0xc3)))
        _, sites = program(bodies+[b"\xc3"])
        entry = sites[-1]
        caller = bytearray.fromhex("53 48 83 ec 20 48 89 cb")
        for dest in sites[1:-1]:
            caller.extend(bytes.fromhex("48 89 d9 e8"))
            caller.extend(struct.pack("<i", dest-entry-len(caller)-4))
        caller.extend(bytes.fromhex("48 83 c4 20 5b c3"))
        write(bodies+[caller], range(1, len(sites)-1), caller_info, callee_info)
        commands = f"fields {entry:x} 128\nfields {entry:x} 128\n"
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off"], input=commands.encode(),
                                      env=env, timeout=30)
        first, second = map(json.loads, raw.splitlines())
        assert first == second and "error" not in first and not first["limited"], first
        return [line["rva"] for line in first["lines"]], "callee budget" in first["scope"], sites[1:-1]

    for sizes in ([500], [700, 500, 10], [0]*12):
        rows, limited, sites = check(sizes)
        assert not limited and rows == [a+n for a, n in zip(sites, sizes)], (rows, sites)
    rows, limited, sites = check([5000, 12])
    assert limited and rows == [sites[1]+12], rows
    rows, limited, sites = check([500, 12], callee_info=7)
    assert limited and rows == [sites[1]+12], rows
    rows, limited, sites = check([0]*12, caller_info=False)
    assert limited and rows == sites[:8], rows

    # An earlier query may have reached the budget for a given target.
    # A later one can have more room, or forward a different object.
    def install(order):
        long_helper = b"\x90"*3800 + bytes.fromhex("8b 41 04 c3")
        bodies = [b"\xc3", long_helper, bytes.fromhex("8b 41 08 c3"), bytes.fromhex("ff e0")]
        _, (_, long_ip, short_ip, unknown_ip, entry) = program(bodies+[b"\xc3"])
        for kind in order:
            caller = bytearray()
            if kind in ("pair", "missing"):
                caller.extend(bytes.fromhex("53 48 83 ec 20 48 89 cb"))
                for dest in (long_ip if kind == "pair" else unknown_ip, short_ip):
                    caller.extend(bytes.fromhex("48 89 d9 e8"))
                    caller.extend(struct.pack("<i", dest-entry-len(caller)-4))
                caller.extend(bytes.fromhex("48 83 c4 20 5b c3"))
            else:
                if kind == "copy":
                    caller.extend(bytes.fromhex("48 8d 4a 10"))
                caller.extend(b"\xe9")
                caller.extend(struct.pack("<i", long_ip-entry-len(caller)-4))
            bodies.append(caller)
            entry += (len(caller)+15) & ~15
        return write(bodies, range(1, 4))[4:]

    order = ["pair", "read", "same", "copy", "again", "pair", "missing"]
    entries = install(order)
    for indices in (list(range(len(entries))), list(reversed(range(len(entries))))):
        commands = "".join(f"fields {entries[i]:x} 100\n" for i in indices)
        replies = subprocess.check_output([exe, path, "--session", "--gpu=off"], env=env,
                                          input=commands.encode(), timeout=30).splitlines()
        assert len(replies) == len(order)
        for i, reply in zip(indices, replies):
            row = json.loads(reply)
            text = [v["text"] for v in row["lines"]]
            if order[i] in ("pair", "missing"):
                assert text == ["arg1+0x8 read32"], row
                if order[i] == "pair":
                    assert "callee budget" in row["scope"], row
                else:
                    assert "unresolved indirect jump" in row["scope"], row
            else:
                assert text == ["arg2+0x14 read32" if order[i] == "copy" else "arg1+0x4 read32"], row
                assert "partial" not in row["scope"] and f"at +0x{entries[i]+4*(order[i]=='copy'):x}" in row["scope"], row

    # Collect indirect successors even when skipping a helper's
    # dispatch preview. A later detailed query still needs the target.
    helpers = [b"\xc3", bytes.fromhex("48 8d 05 03 00 00 00 ff e0 cc 8b 41 0c c3")]
    _, (_, target, entry) = program(helpers + [b"\xc3"])
    jump = b"\xe9" + struct.pack("<i", target-entry-5)
    write(helpers + [jump], [1])
    commands = f"fields {entry:x}\nfunction-asm {target:x}\nfields {target:x}\nfields {entry:x}\n"
    raw = subprocess.check_output([exe, path, "--session", "--gpu=off"], env=env,
                                  input=commands.encode(), timeout=30)
    via, listing, direct, repeated = map(json.loads, raw.splitlines())
    assert via == repeated and via["lines"] == direct["lines"], via
    assert [v["text"] for v in via["lines"]] == ["arg1+0xc read32"], via
    assert f"-> +0x{target+10:x}" in listing["lines"][1]["text"], listing

    # A known stop can follow a diamond. An unknown local successor
    # permits observations only on the guaranteed straight-line prefix.
    for raw, expected, reason in [
        ("8b 41 04", [4], "extent ends at fall-through"),
        ("8b 41 04 85 d2 74 03 8b 41 08 cc", [4, 8], "interrupt transfer"),
        ("8b 41 04 85 d2 74 03 8b 41 08 ff e0", [4], "unresolved indirect jump"),
        ("8b 41 04 cd 03 8b 41 08 c3", [4], "interrupt transfer"),
    ]:
        helpers = [b"\xc3", bytes.fromhex(raw)]
        _, (_, target, entry) = program(helpers + [b"\xc3"])
        jump = b"\xe9" + struct.pack("<i", target-entry-5)
        write(helpers + [jump], [1])
        row = json.loads(subprocess.check_output([exe, path, "--session", "--gpu=off"], env=env,
                                                input=f"fields {entry:x}\n".encode(), timeout=30))
        assert [x["text"] for x in row["lines"]] == [f"arg1+0x{k:x} read32" for k in expected], row
        assert "partial: callee" in row["scope"] and reason in row["scope"], row


def check_index_arithmetic(exe, root):
    # Independent bit-vector oracle. Keep a small final displacement so
    # every computed address also has an exact, printable field offset.
    rng = random.Random(91871)

    def step(w, x):
        mask = (1 << w) - 1
        sign = 1 << (w - 1)
        x &= mask
        imm = rng.getrandbits(8)
        value = imm if imm < 128 else imm - 256
        n = imm & (w - 1)
        opcode, out = rng.choice([
            ("6b c0", x * value), ("83 c0", x + value), ("83 e8", x - value),
            ("83 e0", x & value), ("83 c8", x | value), ("83 f0", x ^ value),
            ("c1 e0", x << n), ("c1 e8", x >> n), ("c1 f8", ((x ^ sign) - sign) >> n),
        ])
        return bytes.fromhex(("48 " if w == 64 else "") + opcode) + bytes([imm]), out & mask

    def sample():
        x = rng.getrandbits(64)
        code = b"\x48\xb8" + struct.pack("<Q", x)
        for _ in range(rng.randrange(1, 10)):
            op, x = step(rng.choice([32, 64]), x)
            code += op
        disp, shift = rng.randrange(97), rng.randrange(4)
        code += b"\x25\xff\x00\x00\x00\x8b\x44" + bytes([shift * 64 + 1, disp, 195])
        return code, ((x & 255) << shift) + disp

    cases = [sample() for _ in range(4096)]
    data, ips = program([b"\xc3"] + [code for code, _ in cases])
    path = root/"arithmetic.dll"
    path.write_bytes(data)
    commands = "".join(f"fields {ip:x}\nexplain {ip:x}\n" for ip in ips[1:])
    raw = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                  input=commands.encode(), timeout=60)
    lines = raw.splitlines()
    assert len(lines) == 2 * len(cases)
    for i, (code, d) in enumerate(cases):
        field, body = (json.loads(r)["lines"] for r in lines[2*i:2*i+2])
        expect = f"return mem32[arg1 + {d}]" if d else "return mem32[arg1]"
        assert [r["text"] for r in field] == [f"arg1+0x{d:x} read32"], (code.hex(), d, field)
        assert [r["text"] for r in body] == [expect], (code.hex(), d, body)


def index_views(exe, path, *commands):
    raw = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30)
    result = list(map(json.loads, raw.splitlines()))
    assert len(result) == len(commands)
    for i, row in enumerate(result):
        if (ref := row.pop("scope_ref", None)) is not None:
            assert i and ref == "prev"
            row["scope"] = result[i-1]["scope"]
    return result


def check_index_choices(exe, root):
    """An offset set qualifies one observation, including after a cached explain."""
    path = root/"index_choices.dll"
    flag = "31 c0 85 d2 0f 94 c0 "
    load = "8b 44 c1 14 c3"
    dynamic = "arg1[rax*8]+0x14 read32"
    pair = " (offset in {+0x14, +0x1c})"
    bounded = "arg1[rdx*4]+0x8 read32"
    tail = "8b 44 91 08 c3 31 c0 c3"
    # The old RAX holds 0x100000001. A false CMOVNZ EAX,EDX still
    # clears its high half, so both 1 and 3 pass the following check.
    cmov = "48 b8 01 00 00 00 01 00 00 00 ba 03 00 00 00 45 85 c0 0f 45 c2 "
    cases = [
        (cmov+"48 83 f8 03 77 05 "+load+" 31 c0 c3", 27, dynamic+" (offset in {+0x1c, +0x2c})"),
        (flag+load, 7, dynamic+pair),
        ("0f 95 c0 0f b6 c0 "+load, 6, dynamic+pair),
        ("31 c0 85 d2 0f 95 c4 "+load, 7, dynamic+" (offset in {+0x14, +0x814})"),  # AH
        ("b8 00 01 00 00 85 d2 0f 95 c0 "+load, 10, dynamic+" (offset in {+0x814, +0x81c})"),
        ("8b c2 83 e0 05 "+load, 5, dynamic+" (offset in {+0x14, +0x1c, +0x34, +0x3c})"),
        ("85 d2 74 07 b8 02 00 00 00 eb 05 b8 03 00 00 00 "+load, 16, dynamic+" (offset in {+0x24, +0x2c})"),
        ("85 d2 74 09 48 c7 c0 fe ff ff ff eb 07 48 c7 c0 ff ff ff ff 8b 04 81 c3", 20,
         "arg1[rax*4]+0x0 read32 (offset in {-0x8, -0x4})"),
        ("48 83 c1 18 "+flag+load, 11, "arg1[rax*8]+0x2c read32 (offset in {+0x2c, +0x34})"),
        (flag+"89 54 c1 14 c3", 7, "arg1[rax*8]+0x14 write32"+pair),
        (flag+"01 54 c1 14 c3", 7, "arg1[rax*8]+0x14 read/write32"+pair),
        ("48 83 fa 02 77 05 "+tail, 6, bounded+" (offset in {+0x8, +0xc, +0x10})"),
        ("89 d2 83 fa 02 77 05 "+tail, 7, bounded+" (offset in {+0x8, +0xc, +0x10})"),
        # Short copy. EDX < 8, bit 2 clear, bit 1 set, followed by MOV EDX,EDX.
        ("83 fa 08 73 11 f6 c2 04 75 0c f6 c2 02 74 07 89 d2 0f b7 44 11 fe c3", 17,
         "arg1[rdx]-0x2 read16 (offset in {+0x0, +0x1})"),
        (flag+"83 e0 fe "+load, 10, "arg1+0x14 read32"),  # fixed index
        ("0f 95 c0 "+load, 3, dynamic),                    # unknown upper bits
        ("83 fa 02 77 05 "+tail, 5, bounded),             # CMP EDX preserves high RDX
        ("31 d2 0f 94 c2 99 8b 44 91 08 c3", 6, bounded),  # implicit CDQ clobber
        ("48 89 cb "+flag+"ff d2 8b 44 c3 14 c3", 12, dynamic),
        ("8b c2 83 e0 07 "+load, 5, dynamic),             # too many possibilities
        (flag+"8b 84 c1 ff ff ff 7f c3", 7, "arg1[rax*8]+0x7fffffff read32"),
    ]
    child = flag+"48 8b 44 c1 08 8b 40 14 c3"
    data, entries = program([b"\xc3"]+[bytes.fromhex(code) for code, _, _ in cases]+[bytes.fromhex(child)])
    path.write_bytes(data)

    fields = [f"fields {ip:x}" for ip in entries[1:]]
    cold = index_views(exe, path, *fields)
    warm = index_views(exe, path, *(cmd for ip in entries[1:] for cmd in (f"explain {ip:x}", f"fields {ip:x}")))
    assert cold == warm[1::2]
    assert "mem32[arg1 + 44]" not in str(warm[0]) and "? 3 : 1" in str(warm[0]), warm[0]
    for (code, offset, expected), ip, row in zip(cases, entries[1:-1], cold[:-1], strict=True):
        assert row["lines"] == [{"rva": ip+offset, "text": expected}], (code, row)
    ip = entries[-1]
    page, more, asm = index_views(exe, path, fields[-1]+" 1", "next", "asm @1 1")
    assert cold[-1]["lines"] == page["lines"]+more["lines"] == [
        {"rva": ip+7, "text": "arg1[rax*8]+0x8 read64 ptr (offset in {+0x8, +0x10})"},
        {"rva": ip+12, "text": "*(arg1[rax*8]+0x8)+0x14 read32"}]
    assert asm["lines"][0]["rva"] == ip+12, asm

    path = root/"index_choices.elf"
    code = bytes.fromhex("31 c0 85 f6 0f 94 c0 8b 44 c7 14 c3")
    data = framed()
    data[0x230:0x230+len(code)] = code
    struct.pack_into("<I", data, 0x334, len(code))
    path.write_bytes(data)
    whole, _, repeat, raw = index_views(exe, path, "fields 1030", "explain 1030", "fields 1030", "function-asm 1030")
    assert whole == repeat and whole["lines"] == [{"rva": 0x1037, "text": dynamic+pair}], whole
    assert "rdi+rax*8" in str(raw), raw


def check_indexed_objects(exe, root):
    path = root/"indexed_objects.dll"
    narrow = "0f b6 c2 "
    mask = "89 d0 83 e0 01 c1 e0 05 "
    load = "8b 44 08 10 c3"
    parent = "4c 8b 41 08 "
    child = "42 8b 44 00 10 c3"
    read = "arg1[rax]+0x10 read32"
    slots = read+" (offset in {+0x10, +0x30})"
    indirect = "*(arg1+0x8)[rax]+0x10 read32 load@+0x{site:x}"
    cases = [
        (mask+load, [(8, slots)]),                 # RAX + RCX
        (mask+"8b 44 01 10 c3", [(8, slots)]),    # RCX + RAX
        ("48 83 c1 18 "+mask+load, [(12, "arg1[rax]+0x28 read32 (offset in {+0x28, +0x48})")]),
        (narrow+load, [(3, read)]),
        (narrow+"89 54 08 10 c3", [(3, "arg1[rax]+0x10 write32")]),
        (narrow+"ff 44 08 10 c3", [(3, "arg1[rax]+0x10 read/write32")]),
        (narrow+"48 8b 44 08 10 8b 40 04 c3", [(3, "arg1[rax]+0x10 read64")]),
        (parent+narrow+child, [(0, "arg1+0x8 read64"), (7, indirect)]),
        # A dword needs independent evidence for the other addend.
        (parent+"89 d0 "+child, [(0, "arg1+0x8 read64")]),
        (parent+"41 8b 40 04 89 d0 "+child,
         [(0, "arg1+0x8 read64 ptr"), (4, "*(arg1+0x8)+0x4 read32"), (10, indirect)]),
        (parent+narrow+"42 8b 54 00 10 89 d0 "+child, [(0, "arg1+0x8 read64"), (7, indirect)]),
        # RDX at the parent read and RDX at the child read differ.
        ("4c 8b 44 d1 08 0f b6 d2 42 8b 44 02 10 c3",
         [(0, "arg1[rdx*8]+0x8 read64"), (8, "*(arg1[rdx*8]+0x8)[rdx]+0x10 read32 load@+0x{site:x}")]),
        ("89 d0 "+load, []), ("88 d0 "+load, []), ("b8 01 00 00 00 "+load, []),
        (narrow+"8b 44 48 10 c3", []),             # scale 2
        (narrow+"62 f1 ff 09 6f 04 08 c3", []),    # masked lanes
        ("0f b6 ea 8b 44 0d 10 c3", []),          # RBP
        (narrow+"8d 44 08 10 8b 00 c3", []),      # LEA
        (narrow+"64 "+load, []), (narrow+"ff d2 "+load, []),
        ("48 83 f9 05 77 08 "+narrow+load+" 31 c0 c3", []),
        ("48 83 f9 05 75 08 "+narrow+load+" 31 c0 c3", []),
        ("85 d2 74 03 "+narrow+load, []),          # bypassed extension
        ("8b 51 14 "+narrow+"8b 54 08 10 8b 41 18 c3",
         [(0, "arg1+0x14 read32"), (6, read), (10, "arg1+0x18 read32")]),
    ]
    data, entries = program([b"\xc3"]+[bytes.fromhex(code) for code, _ in cases])
    path.write_bytes(data)
    cold = index_views(exe, path, *(f"fields {ip:x}" for ip in entries[1:]))
    warm = index_views(exe, path, *(cmd for ip in entries[1:] for cmd in (f"explain {ip:x}", f"fields {ip:x}")))
    assert cold == warm[1::2]
    for (code, expected), ip, reply in zip(cases, entries[1:], cold, strict=True):
        assert reply["lines"] == [{"rva": ip+d, "text": t.replace("{site:x}", f"{ip:x}")}
                                  for d, t in expected], (code, reply)
    _, middle, asm = index_views(exe, path, f"fields {entries[-1]:x} 1", "next", "asm @1 1")
    assert middle["lines"] == cold[-1]["lines"][1:2] and asm["lines"][0]["rva"] == entries[-1]+6
    assert "rax+rcx*1" in str(asm), asm

    # An extra local observation must preserve the caller's forwarded argument.
    caller = bytes.fromhex(narrow+"8b 54 08 10 e9 e4 ff ff ff")
    data, entries = program([b"\xc3", b"\x8b\x41\x08\xc3", caller])
    path.write_bytes(data)
    whole, = index_views(exe, path, "fields 1020")
    assert whole["lines"] == [{"rva": 0x1023, "text": read},
                             {"rva": 0x1010, "text": "arg1+0x8 read32 via +0x1027"}], whole

    path = root/"indexed_objects.elf"
    code = bytes.fromhex("89 f0 83 e0 01 c1 e0 05 8b 44 38 c0 c3")
    data = framed()
    data[0x230:0x230+len(code)] = code
    struct.pack_into("<I", data, 0x334, len(code))
    path.write_bytes(data)
    whole, asm = index_views(exe, path, "fields 1030", "asm @1 1")
    assert whole["lines"] == [{"rva": 0x1038, "text": "arg1[rax]-0x40 read32 (offset in {-0x40, -0x20})"}]
    assert "rax+rdi*1" in str(asm), asm


def check_entry_index_addresses(exe, root):
    """Observe the executed access, not the arithmetic building its address."""
    path = root/"entry_index_addresses.elf"
    cases = [
        ("add", "48 63 f6 48 c1 e6 05 48 01 f7 f2 0f 58 87 40 06 00 00 "
                "c6 87 38 06 00 00 01 f2 0f 11 87 40 06 00 00 c3",
         [(10, "s", "+0x640", "read64"), (18, "s", "+0x638", "write8"), (25, "s", "+0x640", "write64")]),
        ("swapped", "48 63 f6 48 c1 e6 05 f2 0f 5a 84 3e 40 06 00 00 c3", [(7, "s", "+0x640", "read64")]),
        ("lea_copy", "48 63 f6 48 c1 e6 05 48 8d 04 3e 90 49 89 c2 41 0f bf 42 f4 c3", [(15, "s", "-0xc", "read16")]),
        ("zero_extend", "89 f6 48 c1 e6 05 48 01 f7 0f b6 47 10 c3", [(9, "u", "+0x10", "read8")]),
        ("scaled_root", "48 63 f6 48 c1 e6 05 f2 0f 5a 84 7e 40 06 00 00 c3", []),
        ("reload", "48 63 f6 48 89 17 48 8b 3f 48 c1 e6 05 48 01 f7 8b 47 04 c3", []),
        ("branch", "85 d2 74 03 48 63 f6 48 c1 e6 05 48 01 f7 8b 47 04 c3", []),
        ("partial", "48 63 f6 66 89 c6 48 c1 e6 05 48 01 f7 8b 47 04 c3", []),
        ("implicit", "48 63 d6 99 48 c1 e2 05 48 01 d7 8b 47 04 c3", []),
        ("addr32", "48 63 f6 48 c1 e6 05 48 01 f7 67 8b 47 04 c3", []),
    ]
    for name, encoding, rows in cases:
        code = bytes.fromhex(encoding)
        data = framed()
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        cold, raw, body, warm = index_views(exe, path, "fields 1030 16", "function-asm 1030 32",
                                            "explain 1030", "fields 1030 16")
        assert cold == warm and not cold["limited"] and not raw["limited"], (name, cold, warm, raw)
        expected = []
        for offset, extension, delta, direction in rows:
            idx = "i64(i32(entry.rsi))" if extension == "s" else "u64(u32(entry.rsi))"
            expected.append({"rva": 0x1030+offset, "text": f"entry.rdi[32*{idx}]{delta} {direction}"})
        if name == "reload":
            # Do not turn a store/reload into the old entry value. Keep
            # the original write and read through the actual root visible.
            assert [(r["rva"], r["text"]) for r in cold["lines"]] == [
                (0x1033, "arg1+0x0 read/write64 read@+1036")], cold
        else:
            assert [(r["rva"], r["text"]) for r in cold["lines"]] == [
                (r["rva"], r["text"]) for r in expected], (name, cold)
        if expected:
            page, anchor = index_views(exe, path, "fields 1030 1", "asm @1 1")
            assert page["lines"] == cold["lines"][:1] and anchor["lines"][0]["rva"] == expected[0]["rva"], (
                name, page, anchor)
            assert anchor["lines"][0]["text"] == {r["rva"]: r["text"] for r in raw["lines"]}[expected[0]["rva"]]
        if name == "swapped":
            # The destination is f32 but the instruction consumes m64.
            assert (0x1037, "cvtsd2ss xmm0, qword ptr [rsi+rdi*1+0x640]") in [
                (r["rva"], r["text"]) for r in raw["lines"]], raw
        assert "entry.rdi[32*" not in str(body), (name, body)
        if name == "add":
            # The same bytes with no known function owner do not establish
            # which physical register versions were present at entry.
            struct.pack_into("<H", data, 56, 3)  # Hide the GNU_EH_FRAME program header.
            path.write_bytes(data)
            unowned, = index_views(exe, path, "fields 1030")
            assert not unowned["lines"], unowned


def check_gather_fields(exe, root):
    """A memory lane is a conditional observation, not a contiguous field."""
    path = root/"gather_table.elf"
    dps = "c4 e2 65 92 0c 87"
    cases = [
        ("f32", dps, 0, "arg1[i32(ymm0[lane])*4]+0x0 gather read32 (0..8 lanes, i32(ymm3[lane]) < 0)"),
        ("dword_copy_offset", "48 89 f9 48 8d 49 18 c4 e2 65 90 4c 81 f8", 7,
         "arg1[i32(ymm0[lane])*4]+0x10 gather read32 (0..8 lanes, i32(ymm3[lane]) < 0)"),
        ("f64_dword_index", "48 89 f9 c4 e2 8d 92 24 d9", 3,
         "arg1[i32(xmm3[lane])*8]+0x0 gather read64 (0..4 lanes, i64(ymm14[lane]) < 0)"),
        ("dword_qword_index", "c4 e2 65 91 0c 87", 0,
         "arg1[i64(ymm0[lane])*4]+0x0 gather read32 (0..4 lanes, i32(xmm3[lane]) < 0)"),
        ("qword_xmm", "c4 e2 e1 91 0c c7", 0,
         "arg1[i64(xmm0[lane])*8]+0x0 gather read64 (0..2 lanes, i64(xmm3[lane]) < 0)"),
        ("k_mask", "62 f2 7d 49 92 0c 87", 0, ""),
        ("addr32", "67 "+dps, 0, ""),
        ("fs", "64 "+dps, 0, ""),
        ("different_roots", "85 d2 74 03 48 89 f7 "+dps, 7, ""),
        ("partial_base", "40 88 f7 "+dps, 3, ""),
        ("narrow_base", "89 f7 "+dps, 2, ""),
        ("no_base", "c4 e2 65 92 0c 85 20 00 00 00", 0, ""),
    ]
    for name, encoding, at, row in cases:
        before, after = bytes.fromhex("8b 46 04"), bytes.fromhex("89 06 c3")
        body = bytes.fromhex(encoding)
        code = before + body + after
        data = framed()
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        rva = 0x1030 + len(before) + at
        first, raw, explain, warm = index_views(exe, path, "fields 1030", "function-asm 1030 32",
                                                "explain 1030", "fields 1030")
        expected = [{"rva": 0x1030, "text": "arg2+0x4 read32"}]
        if row:
            expected.append({"rva": rva, "text": row})
        expected.append({"rva": 0x1030+len(before)+len(body), "text": "arg2+0x0 write32"})
        assert not first["limited"] and first == warm and first["lines"] == expected, (name, first, expected)
        assert "gather read" not in str(explain) and not raw["limited"], (name, explain, raw)
        source = next(r for r in raw["lines"] if r["rva"] == rva)
        assert "gather" in source["text"], (name, source)
        if row:
            page, second, third, again, middle, anchor = index_views(
                exe, path, "fields 1030 1", "next", "next", "fields 1030 1", "next", "asm @1 1")
            assert not third["limited"] and page["lines"] + second["lines"] + third["lines"] == expected, (
                name, page, second, third)
            assert again == page and middle == second and anchor["lines"] == [source], (name, again, middle, anchor)
        if name == "f32":
            struct.pack_into("<H", data, 56, 3)  # Drop the GNU_EH_FRAME owner.
            path.write_bytes(data)
            unowned, = index_views(exe, path, "fields 1030")
            assert "gather read" not in str(unowned), unowned


def check_vex_masked_stores(exe, root):
    """Report the mask at each original store, not a full vector write."""
    path = root/"masked_tail_stores.elf"
    ps = "c4 e2 7d 2e 0f"
    cases = [
        ("different_masks", ps+" c4 e2 6d 2e 1f c5 fc 29 0f c3",
         [(0, "arg1+0x0 write256; nominal width; masked write 8x32 {ymm0.sign} @+1030"
              "; masked write 8x32 {ymm2.sign} @+1035; other write")],
         [(0, "vmaskmovps [rdi], ymm0, ymm1"), (5, "vmaskmovps [rdi], ymm2, ymm3"),
          (10, "vmovaps [rdi], ymm1")]),
        ("same_register_new_value", ps+" c5 fd 76 c0 "+ps+" c5 fc 29 0f c3",
         [(0, "arg1+0x0 write256; nominal width; masked write 8x32 {ymm0.sign} @+1030"
              "; masked write 8x32 {ymm0.sign} @+1039; other write")],
         [(0, "vmaskmovps [rdi], ymm0, ymm1"), (5, "vpcmpeqd ymm0, ymm0, ymm0"),
          (9, "vmaskmovps [rdi], ymm0, ymm1")]),
        ("xmm_qword_overlap", "c4 e2 e9 8e 5f 10 8b 47 14 c3",
         [(0, "arg1+0x10 write128 overlap; nominal width/overlap; masked write 2x64 {xmm2.sign} @+1030"),
          (6, "arg1+0x14 read32 overlap")],
         [(0, "vpmaskmovq [rdi+0x10], xmm2, xmm3"), (6, "mov eax, [rdi+0x14]")]),
        ("first_pass", "85 f6 74 0d c4 e2 f5 8e 07 48 83 c7 08 ff ce 75 f3 c3",
         [(4, "arg1+0x0 write256; nominal width; masked write 4x64 {ymm1.sign} @+1034 (first pass)")],
         [(4, "vpmaskmovq [rdi], ymm1, ymm0"), (9, "add rdi, 0x08")]),
        ("load_only", "c4 e2 71 8c 1f c3", [(0, "arg1+0x0 read128")],
         [(0, "vpmaskmovd xmm3, xmm1, [rdi]")]),
        ("unmasked", "c5 fc 29 0f c3", [(0, "arg1+0x0 write256")], [(0, "vmovaps [rdi], ymm1")]),
        ("unknown_base", "89 f7 "+ps+" c3", [], [(2, "vmaskmovps [rdi], ymm0, ymm1")]),
    ]
    for name, encoding, expected, instructions in cases:
        code = bytes.fromhex(encoding)
        data = framed()
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        cold, raw, body, warm = index_views(exe, path, "fields 1030", "function-asm 1030 32",
                                            "explain 1030", "fields 1030")
        assert cold == warm and not cold["limited"] and not raw["limited"], (name, cold, warm, raw)
        assert cold["lines"] == [{"rva": 0x1030+off, "text": row} for off, row in expected], (name, cold)
        assert ".sign}" not in str(body), (name, body)
        by_rva = {row["rva"]: row["text"] for row in raw["lines"]}
        assert all(by_rva[0x1030+off] == row for off, row in instructions), (name, raw)
        if expected:
            one, at = index_views(exe, path, "fields 1030 1", "asm @1 1")
            assert one["lines"] == cold["lines"][:1], (name, one, cold)
            anchor = 0x1030+expected[0][0]
            assert at["lines"] == [{"rva": anchor, "text": by_rva[anchor]}], (name, at)


def check_nested_extensions(exe, root):
    # The address is already proved by the ordinary fields walk. Only a
    # single physical extending load can describe this derived row.
    path = root/"nested_extensions.dll"
    cases = [
        ("48 8b 41 10 48 63 04 90 c3", 4, "*(arg1+0x10)[rdx*4]+0x0 read32 sign-extended to 64"),
        ("48 8b 41 10 48 8b 04 d0 c3", 4, "*(arg1+0x10)[rdx*8]+0x0 read64"),
        # Other extending widths deliberately keep the old rendering.
        ("4c 8b 41 10 41 0f bf 04 50 c3", 4, "*(arg1+0x10)[rdx*2]+0x0 read16"),
        ("4c 8b 41 10 41 0f b7 04 50 c3", 4, "*(arg1+0x10)[rdx*2]+0x0 read16"),
        # The load is plain m32; CDQE extends the register, not this access.
        ("48 8b 41 10 8b 04 90 48 98 c3", 4, "*(arg1+0x10)[rdx*4]+0x0 read32"),
        # Same subfield, but independent reads or a write between them.
        ("48 8b 41 10 4c 63 40 04 8b 40 04 c3", 4, "*(arg1+0x10)+0x4 read32"),
        ("48 8b 41 10 4c 63 40 04 89 50 04 8b 40 04 c3", 4, "*(arg1+0x10)+0x4 read/write32"),
        # No shown nested read through a truncated address.
        ("48 8b 41 10 67 48 63 04 90 c3", None, ""),
    ]
    data, entries = program([b"\xc3"]+[bytes.fromhex(code) for code, _, _ in cases])
    path.write_bytes(data)
    ips = entries[1:]
    fields = [f"fields {ip:x} 16" for ip in ips]
    rows = index_views(exe, path, *fields, f"function-asm {ips[0]:x} 10", f"explain {ips[0]:x}", fields[0])
    for i, (_, offset, label) in enumerate(cases):
        # First the real base load, then exactly the existing nested row.
        result = [(line["rva"], line["text"]) for line in rows[i]["lines"]]
        want = [(ips[i], "arg1+0x10 read64"+(" ptr" if offset is not None else ""))]
        if offset is not None:
            if i==6:
                label += f" write@+{ips[i]+8:x}"
            want.append((ips[i]+offset, label))
        assert result == want and not rows[i]["limited"], (i, rows[i], want)
    assert rows[-3]["lines"][1] == {"rva": ips[0]+4, "text": "movsxd rax, dword ptr [rax+rdx*4]"}, rows[-3]
    assert "extended to " not in str(rows[-2]) and rows[-1] == rows[0], rows[-2:]

    # The loop may execute zero times. Preserve the conditional first-pass
    # scope and the different 32/64-bit physical element widths.
    path = root/"nested_extension_first_pass.elf"
    arm = ("48 8b 47 10 48 85 f6 7e 19 4c 8d 04 b0 31 d2 48 63 08 48 83 c0 04 "
           "48 01 ca 49 39 c0 75 f1 48 89 d0 c3 31 c0 c3")
    long_arm = arm.replace("4c 8d 04 b0", "4c 8d 04 f0").replace("48 63 08", "48 8b 08").replace("c0 04", "c0 08")
    for code, use, ins in ((arm, "read32 sign-extended to 64", "movsxd rcx, dword ptr [rax]"),
                           (long_arm, "read64", "mov rcx, [rax]")):
        data = framed()
        buf = bytes.fromhex(code)
        data[0x230:0x230+len(buf)] = buf
        struct.pack_into("<I", data, 0x334, len(buf))
        path.write_bytes(data)
        first, raw, ordinary, again = index_views(exe, path, "fields 1030 16", "function-asm 1030 32",
                                                  "explain 1030", "fields 1030 16")
        assert first == again and not first["limited"] and not raw["limited"], (first, raw)
        assert [(x["rva"], x["text"]) for x in first["lines"]] == [
            (0x1030, "arg1+0x10 read64"), (0x103f, f"*(arg1+0x10)+0x0 {use} (first pass)")], first
        assert {"rva": 0x103f, "text": ins} in raw["lines"] and "extended to " not in str(ordinary), (raw, ordinary)


def check_index_numeric_reads(exe, root):
    path = root/"indexed_numeric_reads.dll"
    # Treat only the exact m32 operand as i32 or f32. A raw MOVSS
    # neither commits to numerical arithmetic nor to a storage type.
    fixtures = [
        "48 8b 41 10 f3 0f 2a 04 90 f3 41 0f 59 04 90 c3",
        "48 8b 41 10 f3 0f 10 04 90 f3 41 0f 10 0c 90 c3",
        "48 8b 41 10 f3 0f 2a 40 04 f3 0f 59 40 04 c3",
    ]
    data, entries = program([bytes.fromhex("c3")]+[bytes.fromhex(code) for code in fixtures])
    path.write_bytes(data)
    a, b, c = entries[1:]
    rows = index_views(exe, path, *(f"fields {site:x} 20" for site in (a,b,c)),
                        f"function-asm {a:x} 20", f"fields {a:x} 20")
    first, copy, mixed, raw, again = rows
    assert first == again and not first["limited"], rows
    summary = lambda r: [(x["rva"], x["text"]) for x in r["lines"]]
    prefix, source, coefficient = "arg1+0x10 read64 ptr", "*(arg1+0x10)[rdx*4]+0x0 read32", "arg3[rdx*4]+0x0 read32"
    assert summary(first) == [(a, prefix), (a+4, source+" i32 converted to f32"),
                              (a+9, coefficient+" f32 input to mulss")], first
    assert summary(copy) == [(b, prefix), (b+4, source), (b+9, coefficient)], copy
    assert summary(mixed) == [(c, prefix), (c+4, "*(arg1+0x10)+0x4 read32")], mixed
    asm = dict(summary(raw))
    assert asm[a+4]=="cvtsi2ss xmm0, dword ptr [rax+rdx*4]" and asm[a+9]=="mulss xmm0, [r8+rdx*4]", raw


def check_overlapping_extensions(exe, root):
    """Storage overlap is not uncertainty about a specific load opcode."""
    path = root/"overlapping_extensions.elf"
    cases = [
        ("same_slot_versions", "48 8b 07 0f bf 4f 04 66 89 57 04 0f b7 57 04 c3", [
            (0x0, "arg1+0x0 read64 overlap"),
            (0x3, "arg1+0x4 read/write16 write@+1037 overlap; sign-extended to 32 @+1033; zero-extended to 32 @+103b"),
        ]),
        ("same_width_only", "0f bf 07 0f b7 0f c3", [
            (0x0, "arg1+0x0 read16 sign-extended to 32; zero-extended to 32 @+1033"),
        ]),
        ("m32_fp_mask", "48 8b 07 48 63 4f 02 f3 0f 59 47 04 f6 47 01 01 c3", [
            (0x0, "arg1+0x0 read64 overlap"),
            (0x3, "arg1+0x2 read32 overlap"),
            (0x7, "arg1+0x4 read32 overlap"),
            (0xc, "arg1+0x1 read8 overlap"),
        ]),
        ("mixed_roots", "48 8b 07 85 d2 75 03 48 89 f7 0f bf 4f 04 c3", [
            (0x0, "arg1+0x0 read64"),
            (0xa, "one of {arg1, arg2}+0x4 read16"),
        ]),
        ("register_extend", "48 8b 07 66 8b 4f 04 0f bf c9 c3", [
            (0x0, "arg1+0x0 read64 overlap"),
            (0x3, "arg1+0x4 read16 overlap"),
        ]),
        ("single_read", "48 8b 07 0f bf 4f 04 c3", [
            (0x0, "arg1+0x0 read64 overlap"),
            (0x3, "arg1+0x4 read16 overlap; sign-extended to 32 @+1033"),
        ]),
    ]
    for name, encoding, expected in cases:
        data = framed()
        code = bytes.fromhex(encoding)
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        cold, raw, body, warm = index_views(exe, path, "fields 1030 24", "function-asm 1030 32",
                                            "explain 1030", "fields 1030 24")
        assert cold == warm, (name, cold, warm)
        assert [(r["rva"], r["text"]) for r in cold["lines"]] == [
            (0x1030+offset, text) for offset, text in expected], (name, cold)
        assert "extended to " not in str(body), (name, body)
        if name != "same_slot_versions":
            continue
        # An intervening write can change all 16 bits. Attribute both
        # interpretations to their own original instruction, not a field type.
        ops = {row["rva"]: row["text"] for row in raw["lines"]}
        assert ops[0x1033] == "movsx ecx, word ptr [rdi+0x04]", raw
        assert ops[0x1037] == "mov [rdi+0x04], dx", raw
        assert ops[0x103b] == "movzx edx, word ptr [rdi+0x04]", raw
        first, rest, anchor = index_views(exe, path, "fields 1030 1", "next", "asm @1 1")
        assert first["lines"]+rest["lines"] == cold["lines"] and not rest["limited"]
        assert anchor["lines"][0]["rva"] == 0x1033 and anchor["lines"][0]["text"] == ops[0x1033]


def check_unique_entry_arms(exe, root):
    """A paid single predecessor supplies current GPR roots, not an old index."""
    path = root/"entry_index_arms.elf"
    cases = [
        ("taken", "83 fe 02 7e 11 83 ee 08 48 63 f6 48 c1 e6 05 48 01 f7 8b 47 04 c3 48 63 f6 48 c1 e6 05 48 01 "
                  "f7 8b 47 04 c3", [(0x20, "entry.rdi[32*i64(i32(entry.rsi))]+0x4 read32")]),
        ("fallthrough", "48 89 f8 83 fe 02 7f 11 48 63 f6 48 89 f7 48 c1 e7 05 48 01 c7 8b 47 04 c3 83 ee 08 48 63 f6 "
                  "48 c1 e6 05 48 01 f7 8b 47 04 c3", [(0x15, "entry.rdi[32*i64(i32(entry.rsi))]+0x4 read32")]),
        ("other_root", "85 c9 74 05 48 89 d7 eb 00 48 63 f6 48 c1 e6 05 48 01 f7 8b 47 04 c3", []),
        ("earlier_index", "48 63 f6 85 d2 74 03 31 c0 c3 48 c1 e6 05 48 01 f7 8b 47 04 c3", []),
        ("intervening_write", "85 d2 74 03 31 c0 c3 48 63 f6 48 c1 e6 05 48 01 f7 89 02 8b 47 04 c3", [(0x11, "arg3+0x0 write32")]),
        ("unsigned_index", "85 d2 74 03 31 c0 c3 89 f6 48 c1 e6 05 48 01 f7 8b 47 04 c3", []),
        ("early_read", "8b 47 08 85 d2 74 03 31 c0 c3 48 63 f6 48 c1 e6 05 48 01 f7 8b 47 04 c3", [(0x0, "arg1+0x8 read32")]),
        ("acyclic_back_edge", "83 fe 02 7e 13 83 ee 08 48 63 f6 48 c1 e6 05 48 01 f7 8b 47 04 eb 00 c3 48 63 f6 48 c1 e6 05 "
                  "48 01 f7 8b 47 04 eb f0", [(0x22, "entry.rdi[32*i64(i32(entry.rsi))]+0x4 read32")]),
    ]
    for name, encoding, expected in cases:
        data = framed()
        code = bytes.fromhex(encoding)
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        cold, raw, body, warm = index_views(exe, path, "fields 1030 24", "function-asm 1030 40",
                                            "explain 1030", "fields 1030 24")
        assert cold == warm and not raw["limited"], (name, cold, warm, raw)
        assert [(r["rva"], r["text"]) for r in cold["lines"]] == [
            (0x1030+offset, text) for offset, text in expected], (name, cold)
        assert "entry.rdi[32*" not in str(body), (name, body)
        if name not in {"taken", "fallthrough", "acyclic_back_edge"}:
            continue
        # Irrespective of physical branch order, the ESI-8 read remains
        # present in asm and must not get the untouched entry ESI witness.
        reads = [r for r in raw["lines"] if r["text"] == "mov eax, [rdi+0x04]"]
        assert len(reads) == 2 and len(cold["lines"]) == 1, (name, raw, cold)
        _, anchor = index_views(exe, path, "fields 1030 1", "asm @1 1")
        assert anchor["lines"][0] in reads and anchor["lines"][0]["rva"] == cold["lines"][0]["rva"], anchor



def check_initial_full_width_addresses(exe, root):
    # These are normal two-limb copy loops, never executed by the test.
    # The first iteration is conditional; a second iteration must not
    # inherit its byte displacements. Index names denote entry bit values.
    path = root/"entry_first_copy.elf"
    cases = [
        ("direct",
         "48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 1c 48 8b 06 4c 8b 46 f8 48 8d 76 f0 48 8d 7f "
         "f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3", [15, 18, 30, 34], []),
        ("shifted",
         "49 89 d2 49 c1 e2 03 48 83 ee 08 4c 01 d6 90 4c 01 d7 48 83 ea 02 72 1c 48 8b 06 4c 8b "
         "46 f8 48 8d 76 f0 48 8d 7f f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3", [24, 27, 39, 43], []),
        ("narrow",
         "89 d2 48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 1c 48 8b 06 4c 8b 46 f8 48 8d 76 f0 48 "
         "8d 7f f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3", [], []),
        ("partial",
         "48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 1f 48 8b 06 4c 8b 46 f8 48 8d 76 f0 48 8d 7f "
         "f0 44 89 cf 48 89 47 08 4c 89 07 48 83 ea 02 73 e1 c3", [15, 18], []),
        ("addr32",
         "48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 20 67 48 8b 06 67 4c 8b 46 f8 48 8d 76 f0 48 "
         "8d 7f f0 67 48 89 47 08 67 4c 89 07 48 83 ea 02 73 e0 c3", [], []),
        ("prefix_load",
         "4d 8b 01 48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 1c 48 8b 06 4c 8b 46 f8 48 8d 76 f0 "
         "48 8d 7f f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3", [], [(0, 'arg6+0x0 read64')]),
        ("multiple",
         "48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 20 85 c9 75 1d 48 8b 06 4c 8b 46 f8 48 8d 76 "
         "f0 48 8d 7f f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3 4c 89 ce eb de", [], []),
        ("bridge_adjust",
         "48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 20 48 8d 7f f8 48 8b 06 4c 8b 46 f8 48 8d 76 "
         "f0 48 8d 7f f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3", [19, 22, 34, 38], []),
        ("bridge_implicit",
         "48 8d 74 d6 f8 48 8d 3c d7 48 83 ea 02 72 1e 53 5b 48 8b 06 4c 8b 46 f8 48 8d 76 f0 48 "
         "8d 7f f0 48 89 47 08 4c 89 07 48 83 ea 02 73 e4 c3", [], []),
    ]
    proof = ["entry.rsi[8*entry.rdx]-0x8 read64 (first pass)",
             "entry.rsi[8*entry.rdx]-0x10 read64 (first pass)",
             "entry.rdi[8*entry.rdx]-0x8 write64 (first pass)",
             "entry.rdi[8*entry.rdx]-0x10 write64 (first pass)"]
    for name, encoding, sites, old in cases:
        code = bytes.fromhex(encoding)
        data = framed()
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        cold, raw, ordinary, warm = index_views(
            exe, path, "fields 1030 32", "function-asm 1030 48", "explain 1030", "fields 1030 32")
        # The transit block in bridge_adjust really changes the destination,
        # unlike padding; interpreting it as inert would give the wrong offsets.
        expected = proof[:2] + ["entry.rdi[8*entry.rdx]-0x10 write64 (first pass)",
                               "entry.rdi[8*entry.rdx]-0x18 write64 (first pass)"] if name == "bridge_adjust" else proof
        want = [(0x1030+rva, text) for rva, text in old + list(zip(sites, expected))]
        assert [(row["rva"], row["text"]) for row in cold["lines"]] == want, (name, cold)
        assert cold == warm and not cold["limited"] and not raw["limited"], (name, cold, warm, raw)
        assert "[8*entry.rdx]" not in str(ordinary), ordinary
        # Raw operands and source references retain precisely the decoded accesses.
        physical = {row["rva"]: row["text"] for row in raw["lines"]}
        for at in sites:
            assert physical[0x1030+at] in {
                "mov rax, [rsi]", "mov r8, [rsi-0x08]", "mov [rdi+0x08], rax", "mov [rdi], r8"
            }, (name, at, physical)
        if sites:
            page, anchor = index_views(exe, path, "fields 1030 1", "asm @1 1")
            assert page["lines"] == cold["lines"][:1]
            assert anchor["lines"] == [{"rva": 0x1030+sites[0], "text": "mov rax, [rsi]"}], anchor


def check_computed_addresses(exe, root):
    """LEA captures the index. Only a later memory operand witnesses a field."""
    path = root/"addressed_records.dll"
    address = "48 8d 44 d1 10 "
    load = "8b 40 04 c3"
    read = "arg1[rdx*8]+0x14 read32 lea@+0x{lea:x}"
    pair = " (offset in {{+0x14, +0x1c}})"
    cases = [
        (address+load, 0, [(5, read)]),
        ("48 8d 4c d1 10 8b 41 04 c3", 0, [(5, read)]),  # replace base
        ("48 8d 54 d1 10 8b 42 fc c3", 0, [(5, "arg1[rdx*8]+0xc read32 lea@+0x{lea:x}")]),
        (address+"31 d2 "+load, 0, [(7, read)]),         # replace index after capture
        (address+"48 83 c0 08 49 89 c2 49 83 ea 04 49 8d 52 08 8b 42 ff c3", 0,
         [(20, "arg1[rdx*8]+0x1b read32 lea@+0x{lea:x}")]),
        (address+"49 89 c2 41 89 52 04 ff 40 04 c3", 0,
         [(8, "arg1[rdx*8]+0x14 write32 lea@+0x{lea:x}"), (12, "arg1[rdx*8]+0x14 read/write32 lea@+0x{lea:x}")]),
        ("83 e2 01 "+address+load, 3, [(8, read+pair)]),
        ("31 d2 45 85 c0 0f 94 c2 "+address+load, 8, [(13, read+pair)]),
        ("83 e2 01 48 8d 84 d1 f0 ff ff 7f 48 83 c0 08 "+load, 3,
         [(15, "arg1[rdx*8]+0x7ffffffc read32 lea@+0x{lea:x}")]),  # one offset exceeds INT32_MAX
        ("48 8b 49 08 "+address+load, 4, [(0, "arg1+0x8 read64"), (9, "*(arg1+0x8)[rdx*8]+0x14 read32 lea@+0x{lea:x}")]),
        ("4c 8b 41 08 48 8b 49 08 "+address+load, 8,
         [(0, "arg1+0x8 read64"), (13, "*(arg1+0x8)[rdx*8]+0x14 read32 load@+0x{second:x} lea@+0x{lea:x}")]),
        (address+"48 8b 00 "+load, 0, [(5, "arg1[rdx*8]+0x10 read64 lea@+0x{lea:x}")]),
        ("ba 02 00 00 00 "+address+load, 5, [(10, "arg1+0x24 read32")]),  # constant remains folded
        (address+"0f 11 10 c3", 0, [(5, "arg1[rdx*8]+0x10 write128 lea@+0x{lea:x}")]),
        (address+"62 f1 fe 28 6f 00 c3", 0, [(5, "arg1[rdx*8]+0x10 read256 lea@+0x{lea:x}")]),
        (address+"90 "*15+load, 0, [(20, read)]),
        ("44 8b 41 08 "+address+"8b 50 04 8b 41 14 c3", 4,
         [(0, "arg1+0x8 read32"), (9, read), (12, "arg1+0x14 read32")]),
    ]
    keep = [
        address+"c3", address+"0f 18 08 c3",           # no data access
        address+"85 d2 75 01 c3 "+load, "85 d2 74 05 "+address+load,
        address+"ff d2 "+load, "48 8d 54 d1 10 99 8b 42 fc c3",  # call and implicit CDQ write
        address+"88 d0 "+load, address+"89 c0 "+load,
        "8d 44 d1 10 "+load, "67 "+address+load,       # truncated result or address
        address+"42 8b 44 40 04 c3", address+"64 "+load, address+"48 0f a3 10 c3",
        "48 8d 44 49 08 "+load, "48 8d 64 d1 10 8b 44 24 04 c3",
        address+"62 f1 ff 09 6f 00 c3", address+"62 f1 fe 2b 7f 00 c3",
        address+"c4 e2 71 2c 00 c3", address+"c4 e2 71 8c 00 c3",
        address+"90 "*16+load,                        # exceeds local walk
    ]
    group = bytes.fromhex(address+"90 "*15+"8b 40 04")
    data, entries = program([b"\xc3"]+[bytes.fromhex(code) for code, _, _ in cases]
                            +[bytes.fromhex(code) for code in keep]+[group*17+b"\xc3"])
    path.write_bytes(data)
    fields = [f"fields {ip:x} 32" for ip in entries[1:]]
    cold = index_views(exe, path, *fields)
    warm = index_views(exe, path, *(cmd for ip in entries[1:] for cmd in (f"explain {ip:x}", f"fields {ip:x} 32")))
    assert cold == warm[1::2]
    for (code, step, expected), ip, reply in zip(cases, entries[1:], cold):
        assert reply["lines"] == [{"rva": ip+d, "text": t.format(lea=ip+step, second=ip+4)}
                                  for d, t in expected], (code, reply)
    for code, reply in zip(keep, cold[len(cases):-1], strict=True):
        assert not reply["lines"], (code, reply)
    # Sixteen 16-step uses exhaust the independent per-function budget.
    assert [line["rva"] for line in cold[-1]["lines"]] == [entries[-1]+i*len(group)+20 for i in range(16)]
    ip = entries[len(cases)]
    _, page, asm = index_views(exe, path, f"fields {ip:x} 1", "next", "asm @1 1")
    assert page["lines"] == cold[len(cases)-1]["lines"][1:2] and asm["lines"][0]["rva"] == ip+9
    assert "mov edx, [rax+0x04]" in str(asm), asm

    caller = bytes.fromhex(address+"8b 50 04 e9 e3 ff ff ff")
    data, _ = program([b"\xc3", b"\x8b\x41\x08\xc3", caller])
    path.write_bytes(data)
    whole, = index_views(exe, path, "fields 1020")
    assert whole["lines"] == [{"rva": 0x1025, "text": read.format(lea=0x1020)},
                             {"rva": 0x1010, "text": "arg1+0x8 read32 via +0x1028"}], whole

    path = root/"addressed_records.elf"
    code = bytes.fromhex("48 8d 04 f7 8b 50 04 66 89 50 08 c3")
    data = framed()
    data[0x230:0x230+len(code)] = code
    struct.pack_into("<I", data, 0x334, len(code))
    path.write_bytes(data)
    whole, = index_views(exe, path, "fields 1030")
    assert whole["lines"] == [{"rva": 0x1034, "text": "arg1[rsi*8]+0x4 read32 lea@+0x1030"},
                             {"rva": 0x1037, "text": "arg1[rsi*8]+0x8 write16 lea@+0x1030"}]


def check_guarded_indexed_stores(exe, root):
    path = root/"guarded_indexed_stores.elf"
    lea = "48 8d 44 b7 10 "
    seed = lea+"39 50 04 "
    read = (0x1035, "arg1[rsi*4]+0x14 read32 lea@+0x1030")
    write = (0x103a, "arg1[rsi*4]+0x14 write32 lea@+0x1030 (jnl@+0x1038 not taken)")
    cases = [
        (seed+"7d 03 89 50 04 8b 77 08 c3",
         [read, (0x103d, "arg1+0x8 read32"), write], 0x103a, "mov [rax+0x04], edx"),
        # Independent carrier and a NOP after Jcc. The read remains 64
        # bits and only the real word store gets the fallthrough witness.
        ("4e 8d 4c c2 10 4d 89 cb 49 39 4b 04 75 06 90 66 41 89 4b 04 c3",
         [(0x1038, "arg3[r8*8]+0x14 read64 lea@+0x1030"),
          (0x103f, "arg3[r8*8]+0x14 write16 lea@+0x1030 (jnz@+0x103c not taken)")],
         0x103f, "mov [r11+0x04], cx"),
        # GCC's untyped scalar max-update: a single original m64 read,
        # flag-producing compare, and m64 write only on the fallthrough.
        ("48 8d 04 f7 f2 0f 10 08 66 0f 2f c1 76 04 f2 0f 11 00 66 0f 28 c1 c3",
         [(0x1034, "arg1[rsi*8]+0x0 read64 lea@+0x1030"),
          (0x103e, "arg1[rsi*8]+0x0 write64 lea@+0x1030 (jbe@+0x103c not taken)")],
         0x103e, "movsd [rax], xmm0"),
        # VEX and an actual 128-bit store are not the legacy scalar witness.
        ("48 8d 04 f7 f2 0f 10 08 66 0f 2f c1 76 04 c5 fb 11 00 66 0f 28 c1 c3",
         [(0x1034, "arg1[rsi*8]+0x0 read64 lea@+0x1030")],
         0x103e, "vmovsd [rax], xmm0"),
        ("48 8d 04 f7 f2 0f 10 08 66 0f 2f c1 76 04 66 0f 11 00 66 0f 28 c1 c3",
         [(0x1034, "arg1[rsi*8]+0x0 read64 lea@+0x1030")],
         0x103e, "movupd [rax], xmm0"),
        # A different predecessor can skip the address capture.
        ("85 c9 74 0a "+seed+"7d 03 89 50 04 c3",
         [(0x1039, "arg1[rsi*4]+0x14 read32 lea@+0x1034")], 0x103e, "mov [rax+0x04], edx"),
        # A branch to its successor or to a store on the taken arm
        # does not establish this fallthrough-only witness.
        (seed+"7d 00 89 50 04 c3", [read], 0x103a, "mov [rax+0x04], edx"),
        (seed+"7d 01 c3 89 50 04 c3", [read], 0x103b, "mov [rax+0x04], edx"),
        (seed+"e3 03 89 50 04 c3", [read], 0x103a, "mov [rax+0x04], edx"),
        # The later register is not the old indexed address.
        (seed+"7d 06 48 89 f8 89 50 04 c3",
         [read, (0x103d, "arg1+0x4 write32")], 0x103d, "mov [rax+0x04], edx"),
        # Do not pass another potentially aliasing write in either part.
        (seed+"7d 06 41 89 10 89 50 04 c3",
         [read, (0x103a, "arg5+0x0 write32")], 0x103d, "mov [rax+0x04], edx"),
        (lea+"41 89 10 39 50 04 7d 03 89 50 04 c3",
         [(0x1035, "arg5+0x0 write32"), (0x1038, "arg1[rsi*4]+0x14 read32 lea@+0x1030")],
         0x103d, "mov [rax+0x04], edx"),
    ]
    for i, (encoded, expected, at, instruction) in enumerate(cases):
        code = bytes.fromhex(encoded)
        data = framed()
        data[0x230:0x230+len(code)] = code
        struct.pack_into("<I", data, 0x334, len(code))
        path.write_bytes(data)
        fields, _, repeat, raw = index_views(exe, path, "fields 1030 40", "explain 1030",
                                            "fields 1030 40", "function-asm 1030 40")
        assert fields == repeat and not fields["limited"], (encoded, fields, repeat)
        assert fields["lines"] == [{"rva": rva, "text": text} for rva, text in expected], (encoded, fields)
        assert {"rva": at, "text": instruction} in raw["lines"], (encoded, raw)
        if i == 0:
            pages = index_views(exe, path, "fields 1030 1", "next", "next")
            assert [p["lines"] for p in pages] == [[line] for line in fields["lines"]], pages
            assert [p.get("next_skip") for p in pages] == [1, 2, None], pages


def check_guarded_address_budget(exe, root):
    path = root/"guarded_address_budget.elf"
    lea = "48 8d 44 b7 10 "
    to_guard = bytes.fromhex(lea+"39 50 04 "+"90 "*12+"7d 04 90 89 50 04")
    straight = bytes.fromhex(lea+"90 "*15+"89 50 04")
    code = to_guard*16+straight*2+b"\xc3"
    data = framed()
    # Relocate the unwind bytes in the file (not in virtual memory) to
    # create room for a single exact, larger executable interval.
    data[0x800:0x840] = data[0x300:0x340]
    struct.pack_into("<QQ", data, 64+56+32, 0x400, 0x400)
    for ph in (2, 3):
        struct.pack_into("<Q", data, 64+56*ph+8, 0x800)
    struct.pack_into("<I", data, 0x834, len(code))
    data[0x230:0x230+len(code)] = code
    path.write_bytes(data)
    # The old walks use 16*14 + 2*16 = 256 charges. The extra edge
    # suffixes spend two independent charges on each of the first
    # eight branches, leaving both final old stores intact.
    whole, = index_views(exe, path, "fields 1030 80")
    old, later = [], []
    for i in range(16):
        ip = 0x1030+i*len(to_guard)
        old.append({"rva": ip+5, "text": f"arg1[rsi*4]+0x14 read32 lea@+0x{ip:x}"})
        if i < 8:
            later.append({"rva": ip+23, "text": f"arg1[rsi*4]+0x14 write32 lea@+0x{ip:x} "
                                               f"(jnl@+0x{ip+20:x} not taken)"})
    for i in range(2):
        ip = 0x1030+16*len(to_guard)+i*len(straight)
        old.append({"rva": ip+20, "text": f"arg1[rsi*4]+0x14 write32 lea@+0x{ip:x}"})
    assert not whole["limited"] and whole["lines"] == old+later, whole


def check_literal_indices(exe, root):
    path = root/"offsets.dll"
    seed, product = "b8 04 00 00 00 ", "48 6b c0 05 "
    load, scaled = "8b 04 01 c3", "8b 44 81 08 c3"
    fixed = [
        (seed + product + load, 20),
        ("31 c0 " + scaled, 8),
        ("b8 ff ff ff ff 48 63 c0 " + scaled, 4),  # MOVSXD, not a 32-bit move
        ("48 c7 c0 fe ff ff ff 48 6b c0 fd " + load, 6),
        ("b8 ff ff ff ff 83 c0 03 " + scaled, 16),  # 32-bit wrap
        (seed + "c1 e0 23 " + scaled, 136),          # masked shift count
        ("48 c7 c0 f8 ff ff ff 48 c1 f8 02 " + scaled, 0),
        ("48 c7 c0 ff ff ff ff 48 c1 e0 3f 8b 04 41 c3", 0),  # scale wraps
        ("b8 01 05 00 00 0f b6 c4 " + scaled, 28),  # AH
        (seed + "48 8d 44 40 fc " + load, 8),
        (seed + "ba 05 00 00 00 48 01 d0 " + scaled, 44),
        ("45 85 c0 74 09 b8 03 00 00 00 ff c0 eb 05 " + seed + scaled, 24),  # 3+1 vs 4
        ("48 83 fa 05 75 05 8b 44 91 08 c3 31 c0 c3", 28),  # fall-through equality
        ("48 83 fa 05 74 03 31 c0 c3 8b 44 91 08 c3", 28),  # taken equality
        ("48 85 d2 75 05 8b 44 91 08 c3 31 c0 c3", 8),
        ("83 fa 05 75 08 48 63 c2 8b 44 81 08 c3 31 c0 c3", 28),  # explicit extension
        ("48 83 fa ff 75 05 8b 44 91 08 c3 31 c0 c3", 4),
    ]
    dynamic = [
        ("85 d2 74 05 " + seed + load, "rax"),       # bypassed definition
        (seed + "85 d2 74 02 ff c0 " + load, "rax"), # different definitions
        (seed + "b4 01 " + load, "rax"),             # partial overwrite
        ("ba 04 00 00 00 99 8b 04 11 c3", "rdx"),   # implicit CDQ output
        (seed + "0f 45 c2 " + scaled, "rax*4"),      # conditional write
        ("b8 ff ff ff ff " + scaled, "rax*4"),      # unsigned offset too large
        (seed + "90 "*16 + load, "rax"),             # outside the local budget
        ("83 fa 05 75 05 8b 44 91 08 c3 31 c0 c3", "rdx*4"),    # cmp edx does not write RDX
        ("48 83 fa 05 74 05 8b 44 91 08 c3 31 c0 c3", "rdx*4"), # inequality
        ("45 85 c0 74 04 48 83 fa 05 75 05 8b 44 91 08 c3 31 c0 c3", "rdx*4"), # skipped CMP
        ("48 83 fa 07 74 06 48 83 fa 05 75 05 8b 44 91 08 c3 31 c0 c3", "rdx*4"),
        ("b8 03 00 00 00 8b 14 81 ff c0 75 f9 c3", "rax*4"),  # loop-carried value
    ]
    extra = [seed + product + tail for tail in (
        "8b 04 01 0f 90 c2 c3",                       # IMUL sets OF for SETO
        "48 8b 4c 24 08 " + load,                     # independent base reload
        "8b 14 01 89 51 14 c3",                       # same field at a literal address
        "8b 14 01 01 d0 c3",                          # live index after the load
    )]
    data, ips = program([b"\xc3"] + [bytes.fromhex(x) for x, _ in fixed+dynamic]
                        + [bytes.fromhex(x) for x in extra])
    path.write_bytes(data)
    at = ips[1]
    def ask(commands, *options):
        raw = subprocess.check_output([exe, path, "--session-compact", *options],
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        result = list(map(json.loads, raw.splitlines()))
        assert len(commands) == len(result) and all("lines" in r for r in result), result
        return ["\n".join(x["text"] for x in r["lines"]) for r in result]

    results = ask([f"fields {ip:x}" for ip in ips[1:]])
    for (code, offset), field in zip(fixed, results):
        assert field == f"arg1+0x{offset:x} read32", (code, field)
    for (code, reg), field in zip(dynamic, results[len(fixed):]):
        assert field.startswith(f"arg1[{reg}]"), (code, field)
    assert results[-2].startswith("arg1+0x14 read/write32 write@"), results[-2]
    guarded = ips[1+next(i for i,(code,_) in enumerate(fixed) if code.startswith("48 83 fa 05 75"))]
    brief, field, assembly = ask([f"{name} {guarded:x}" for name in ("explain", "fields", "function-asm")])
    assert "arg2 != 5" in brief and "mem32[arg1 + 28]" in brief and field == "arg1+0x1c read32", (brief, field)
    assert "rdx*4" in assembly and "cmp rdx" in assembly, assembly
    flags, reload, _, reuse = ask([f"explain {ip:x}" for ip in ips[-4:]])
    assert "imul" in flags and "seto" in flags, flags
    assert "[rsp+8]" in reload and "[rcx+20]" in reload and "rax*=" not in reload, reload
    assert "20 + mem32[arg1 + 20]" in reuse, reuse

    # Reordering queries must not change the machine operands or lose a
    # declared field. The constant belongs to the use, never to the SIB.
    cmds = [f"{name} {at:x}" for name in ("function-asm", "fields", "explain", "decompile", "function-asm")]
    raw, field, brief, full, again = ask(cmds)
    assert raw == again and "imul" in raw and "rcx+rax" in raw, raw
    assert field == results[0] and brief == "return mem32[arg1 + 20]" and brief in full, (brief, full)
    project = root/"layout.dfa"
    project.write_text(f"{at:x} u32 invoice(Bill* p)\nBill+20 u32 rate\n")
    for order in (cmds, cmds[::-1]):
        views = dict(zip(order, ask(order, f"--project={project}")))
        assert views[cmds[1]] == "p->rate +0x14 read32" and views[cmds[2]] == "return p->rate", views
        assert views[cmds[0]] == raw, views


def check(exe, root):
    check_literal_indices(exe, root)
    check_index_choices(exe, root)
    check_indexed_objects(exe, root)
    check_computed_addresses(exe, root)
    check_guarded_indexed_stores(exe, root)
    check_guarded_address_budget(exe, root)
    check_entry_index_addresses(exe, root)
    check_overlapping_extensions(exe, root)
    check_nested_extensions(exe, root)
    check_index_numeric_reads(exe, root)
    check_gather_fields(exe, root)
    check_vex_masked_stores(exe, root)
    check_unique_entry_arms(exe, root)
    check_initial_full_width_addresses(exe, root)
    check_index_arithmetic(exe, root)
    check_bound_helpers(exe, root)
    check_home_inputs(exe, root)
    check_first_slot_inputs(exe, root)
    check_slot_writes(exe, root)
    check_pointer_choices(exe, root)
    check_joined_bases(exe, root)
    check_object_inputs(exe, root)
    path=root/"billing.dll"
    env=dict(os.environ,DFA_CACHE=str(root/"cache"))

    def query(*args):
        p=subprocess.run([exe,path,*args,"--json","--json-errors"],capture_output=True,env=env,timeout=30)
        assert p.returncode==0,p
        return json.loads(p.stdout)

    def body(at=0x1000):
        return "\n".join(row["text"] for row in query(f"--explain={at:x}","--native-limit=80")["lines"])

    def fields(at=0x1000,*args):
        return [r["text"] for r in query(f"--fields={at:x}",*args)["lines"]]

    def pe(*bodies):
        data,addresses=program([bytes.fromhex(x) for x in bodies])
        path.write_bytes(data)
        return addresses

    pe("48 8b 41 20 48 8b 51 18 48 89 10 48 85 d2 74 08 48 8b 49 20 48 89 4a 20 c3")
    accesses=fields()
    assert accesses==["arg1+0x20 read64 ptr","arg1+0x18 read64 ptr",
                      "*(arg1+0x20)+0x0 write64","*(arg1+0x18)+0x20 write64"],accesses
    pages=[query("--fields=entry","--native-limit=2",f"--native-skip={s}") for s in (0,2)]
    assert pages[0]["next_skip"]==2 and not pages[1]["limited"]
    assert pages[0]["lines"]+pages[1]["lines"]==query("--fields=entry")["lines"]
    commands=b"explain entry\nfields entry 2\nnext\nasm @1 1\nfields entry 20\n"
    replies=list(map(json.loads,subprocess.check_output([exe,path,"--session-compact"],input=commands,env=env).splitlines()))
    assert [x["text"] for x in replies[4]["lines"]]==accesses,replies
    assert replies[3]["lines"][0]["rva"]==0x1008,replies

    # Masked VMOVDQU is a nominal span, not proof every lane is touched.
    # Keep the ordinary anchor, both destination modes and the store's own mask.
    pe("c5 fe 6f 01 62 f1 fe 29 6f 01 62 f1 fe aa 6f 01 62 f1 fe 2b 7f 01 c5 fe 7f 01 c3")
    rows=query("--fields=entry")["lines"]
    assert [(r["rva"],r["text"]) for r in rows]==[(0x1000,
        "arg1+0x0 read/write256 write@+1010; nominal width"
        "; masked read 4x64 {k1} dst-merge @+1004; masked read 4x64 {k2} dst-zero @+100a"
        "; masked write 4x64 {k3} @+1010; other read; other write")],rows
    pe("62 f1 ff 09 6f 01 62 f1 7e 2a 7f 01 c3")
    assert fields()==[
        "arg1+0x0 read128 overlap; nominal width/overlap; masked read 8x16 {k1} dst-merge @+1000",
        "arg1+0x0 write256 overlap; nominal width/overlap; masked write 8x32 {k2} @+1006"]
    pe("62 f1 fe 28 6f 01 62 f1 fe 28 7f 01 c3")  # EVEX without a writemask
    assert fields()==["arg1+0x0 read/write256 write@+1006"]

    # Indexed VPCompressQ packs a static maximum of eight qwords, not
    # eight independent destination lanes. Keep equal live indices separate.
    pe("62 f2 fd 49 8b 04 d1 62 f1 fe 48 7f 04 d1 62 f2 fd 4f 8b 04 d1 c3")
    rows=query("--fields=entry")["lines"]
    ordinary="arg1[rdx*8]+0x0 write512"
    prefix=ordinary+"; nominal width; compress-store prefix 0..8x64"
    assert [(r["rva"],r["text"]) for r in rows]==[
        (0x1000,prefix+" {k1} @+1000"),(0x1007,ordinary),(0x100e,prefix+" {k7} @+100e")],rows
    pe("62 f1 fe 48 7f 01 62 f2 fd 49 8b 01 c3")  # aggregate at a fixed address
    assert fields()==["arg1+0x0 write512"]
    for code in ("62 f2 7d 49 8b 04 d1","62 f2 fd 48 8b 04 d1","62 f2 fd 49 8b c2 62 f1 fe 48 7f 04 d1"):
        pe(code+" c3")  # dwords, unmasked, or register destination followed by an ordinary store
        assert fields()==[ordinary]

    # Direct loads show the extension *use*, not a guessed field type or
    # the size of the enclosing GPR. Each line stays anchored to its load.
    pe("66 0f be 01 0f b6 51 01 48 0f bf 41 02 0f b7 41 04 48 63 41 08 8b 41 0c c3")
    expected=[
        (0x1000, "arg1+0x0 read8 sign-extended to 16"),
        (0x1004, "arg1+0x1 read8 zero-extended to 32"),
        (0x1008, "arg1+0x2 read16 sign-extended to 64"),
        (0x100d, "arg1+0x4 read16 zero-extended to 32"),
        (0x1011, "arg1+0x8 read32 sign-extended to 64"),
        (0x1015, "arg1+0xc read32"),
    ]
    rows=query("--fields=entry")["lines"]
    assert [(r["rva"],r["text"]) for r in rows]==expected,rows
    pe("0f be 01 48 0f b6 11 8a 01 0f be 01 c3")
    assert fields()==["arg1+0x0 read8 sign-extended to 32; zero-extended to 64 @+1003; other read @+1007"]
    pe("88 01 0f b6 11 c3")
    assert fields()==["arg1+0x0 read/write8 read@+1002 zero-extended to 32"]
    # The RDTSC *after* a closed retry blocks the whole-body proof, not
    # the write within the retry. CMPXCHG writes the old value on failure.
    seed="8b 41 1c 4c 8d 41 1c "  # load [rcx+28], then take its address in r8
    step="41 89 c2 89 c2 41 83 ca 04 "
    cas="f0 45 0f b1 10 "          # lock cmpxchg [r8], r10d
    def retry(inner=step+cas, start=seed, tail="0f 31 c3"):
        back=(-len(bytes.fromhex(inner))-2) & 255
        pe(start+inner+f"75 {back:02x} "+tail)
        return fields()
    write="arg1+0x1c read/write32 write@+1010"
    why=" (lock cmpxchg: stores source if equal, old otherwise)"
    assert retry()==[write+why]
    assert query("--fields=entry")["lines"][0]["rva"]==0x1000
    assert retry("84 d2 74 05 bb 01 00 00 00 "+step+cas)==[write.replace("1010","1019")+why]
    assert retry(tail="c3")==[write]  # no missing access
    read=["arg1+0x1c read32"]
    for edit in ("41 88 c8 ",                    # r8b partial write
                 "85 d2 74 03 41 fe c0 ",        # partial on one predecessor
                 "e8 ff 7f 00 00 ",              # unknown call
                 "0f 31 ",                       # RDTSC inside the retry
                 "41 c7 01 01 00 00 00 "):       # other memory write
        assert retry(edit+step+cas)==read
    assert retry(step+cas+"41 89 d0 ")==read     # base overwritten before JNZ
    assert retry(step+"66 "+cas)==read           # narrower than the read
    assert retry(start=seed+"85 d2 74 03 49 89 d0 ")==read  # second entry
    assert retry(tail="0f 31 84 d2 74 f3 c3")==read        # back into CAS
    # If the address is in RAX the failed CMPXCHG itself can change it.
    assert retry(step+"f0 44 0f b1 10 ", "8b 41 1c 48 8d 41 1c ")==read

    # Static store sites, not a value set: CMP EDX,EDX skips the second
    # instruction even though the conditional branch has both CFG edges.
    zero="c7 41 04 00000000 "
    one="c7 41 04 01000000 "
    pe(zero+"39 d2 74 07 "+one+"c3")
    assert fields()==["arg1+0x4 write32; static imm-store sites 0x0@+1000 0x1@+100b"]
    # One representative per immediate. Neither a duplicate nor the added
    # site text changes the original access anchor, here a read, not a store.
    pe("8b 41 04 "+zero+zero+one+zero+"8b 41 08 c3")
    first=query("--fields=entry","--native-limit=1")
    assert first["lines"]==[{"rva":0x1000, "text":"arg1+0x4 read/write32 write@+1003; "
                              "static imm-store sites 0x0@+1003 0x1@+1011"}]
    assert first["next_skip"]==1 and fields()[1]=="arg1+0x8 read32"
    pe("48 c7 41 08 00000080 48 c7 41 08 00000000 c3")
    assert fields()==["arg1+0x8 write64; static imm-store sites 0xffffffff80000000@+1000 0x0@+1008"]
    # Same literal or a register write does not establish two literals.
    for middle,tail in (("",zero), ("89 41 04 ",one)):
        pe(zero+middle+tail+"c3")
        assert fields()==["arg1+0x4 write32"]
    # The shared write remains separate from the definite first one.
    pe(zero+"85 c0 74 03 48 89 d1 "+one+"c3")
    assert fields()==["arg1+0x4 write32","one of {arg1, arg2}+0x4 write32"]
    pe(zero+"48 89 d1 "+one+"c3")
    assert fields()==["arg1+0x4 write32","arg2+0x4 write32"]
    pe(zero+"66 c7 41 04 0200 "+one+"c3")
    assert fields()==["arg1+0x4 write32 overlap","arg1+0x4 write16 overlap"]

    # Direct tests and updates are evidence at their own addresses.
    # Distinct masks on the same location must not replace one another.
    pe("f6 41 04 80 80 49 04 10 80 61 04 f7 80 71 04 20 f6 41 04 01 c3")
    assert query("--fields=entry")["lines"]==[{
        "rva":0x1000, "text":"arg1+0x4 read/write8 write@+1004 test mask 0x80; "
        "rmw or mask 0x10 @+1004; rmw and mask 0xf7 @+1008; "
        "rmw xor mask 0x20 @+100c; test mask 0x1 @+1010"}]
    # One fields row must stay bounded even for a long sequence of
    # repeated flags. Do not hide later writes or merge unlike operations.
    pe("80 49 04 04 "*64+"c3")
    assert fields()==["arg1+0x4 read/write8 rmw or mask 0x4 x64"]
    pe("".join(f"f6 41 04 {v:02x} " for v in range(1, 33))
       +"80 49 04 01 80 61 04 fe 80 71 04 01 f6 41 04 01 c3")
    flags=query("--fields=entry", "--native-limit=1")["lines"]
    assert len(flags)==1 and flags[0]["rva"]==0x1000,flags
    detail=flags[0]["text"]
    assert detail.count("test mask")==8 and "test mask 0x1 x2" in detail,detail
    assert "24 more mask sites" in detail and "rmw or mask 0x1 @+1080" in detail,detail
    assert "rmw and mask 0xfe @+1084" in detail and "rmw xor mask 0x1 @+1088" in detail,detail
    # The TEST immediate and both short and long AND encodings extend
    # to 64 bits. Do not widen an actual byte access to a presumed word.
    pe("48 f7 41 08 00000080 48 81 61 10 f7ffffff 48 83 61 18 f7 c3")
    assert fields()==["arg1+0x8 read64 test mask 0xffffffff80000000",
                      "arg1+0x10 read/write64 rmw and mask 0xfffffffffffffff7",
                      "arg1+0x18 read/write64 rmw and mask 0xfffffffffffffff7"]
    pe("83 61 04 f7 66 83 61 08 f7 80 61 0a f7 c3")
    assert fields()==["arg1+0x4 read/write32 rmw and mask 0xfffffff7",
                      "arg1+0x8 read/write16 rmw and mask 0xfff7",
                      "arg1+0xa read/write8 rmw and mask 0xf7"]
    pe("80 49 04 01 80 72 04 02 c3")
    assert fields()==["arg1+0x4 read/write8 rmw or mask 0x1","arg2+0x4 read/write8 rmw xor mask 0x2"]
    pe("48 89 c8 45 85 c0 74 03 48 89 d0 80 48 04 0f c3")
    assert fields()==["one of {arg1, arg2}+0x4 read/write8"]  # no mask attributed to either base
    pe("f0 83 71 04 08 8b 41 08 83 e0 3f 09 51 0c c3")
    # LOCK, a separate register use and a nonconstant mask stay plain.
    assert fields()==["arg1+0x4 read/write32","arg1+0x8 read32","arg1+0xc read/write32"]
    pe("8b 01 80 61 01 f7 c3")
    assert fields()==["arg1+0x0 read32 overlap","arg1+0x1 read/write8 overlap"]
    pe("48 8b 01 80 48 04 0f c3")
    assert fields()==["arg1+0x0 read64 ptr","*(arg1+0x0)+0x4 read/write8"]
    pe("0f b6 01 f6 01 01 80 09 02 c3")
    assert fields()==["arg1+0x0 read/write8 write@+1006 zero-extended to 32; "
                      "test mask 0x1 @+1003; rmw or mask 0x2 @+1006"]
    # A register-only extension following an ordinary load, a same-size
    # MOVSXD and a forwarded callee observation are not direct evidence.
    pe("8a 01 0f be c0 63 51 04 c3")
    assert fields()==["arg1+0x0 read8", "arg1+0x4 read32"]
    _,at=pe("0f be 01 c3","e9 ebffffff")
    assert fields(at)==["arg1+0x0 read8"]
    assert "possible callee accesses via +0x1000 at +0x1010" in query(f"--fields={at:x}")["scope"]
    pe("48 8b 01 0f b7 40 04 c3")
    assert fields()==["arg1+0x0 read64 ptr","*(arg1+0x0)+0x4 read16"]
    labels=root/"layout.dfa"
    pe("80 49 04 01 c3")
    labels.write_text("1000 void pack(Invoice* bill)\nInvoice+4 u8 state\n")
    assert fields(0x1000,"--project="+str(labels))==["bill->state +0x4 read/write8"]
    pe("48 8b 01 0f b7 40 04 c3")
    labels.write_text("1000 u32 tier(Invoice* bill)\nInvoice+0 Customer* buyer\nCustomer+4 u16 grade\n")
    assert fields(0x1000,"--project="+str(labels))==["bill->buyer +0x0 read64 ptr",
                                                    "bill->buyer->grade +0x4 read16"]
    labels.write_text("1000 u32 tier(Invoice& bill)\nInvoice+0 Customer* buyer\nCustomer+4 u16 grade\n")
    project="--project="+str(labels)
    assert fields(0x1000,project)==["bill.buyer +0x0 read64 ptr","bill.buyer->grade +0x4 read16"]
    assert "return bill.buyer->grade" in str(query("--explain=tier",project))
    # Cold code follows the common return in file order, but executes
    # before it. The join needs both paths even when the jump goes backwards.
    pe("85 d2 75 04 8b 41 08 c3 8b 41 10 eb f7")
    assert fields()==["arg1+0x8 read32","arg1+0x10 read32"]
    pe("85 d2 75 04 8b 41 08 c3 48 89 d1 eb f7")
    assert fields()==["one of {arg1, arg2}+0x8 read32"]
    pe("85 d2 75 04 8b 41 08 c3 89 51 08 eb f7")
    assert fields()==["arg1+0x8 read/write32 write@+1008"]
    pe("0f b6 41 01 c3")
    labels.write_text("1000 bool open(Invoice& bill)\nInvoice+1 bool active\n")
    assert fields(0x1000,project)==["bill.active +0x1 read8"]
    assert "bill.active" in str(query("--explain=open",project))
    labels.write_text("1000 void update(Invoice* bill, u32 cents)\nInvoice+8 u32 paid\nInvoice+12 u32 state\n")
    pe("85 d2 74 03 89 51 08 83 c2 01 89 51 0c c3")
    mixed=query("--explain=update",project)["lines"][0]["text"]
    assert "if (cents) bill->paid=cents" in mixed and "bill->state=edx" in mixed, mixed
    assert "cents+=" not in mixed and "bill->state=cents" not in mixed, mixed
    pe("89 d0 89 41 08 48 8b 42 08 c3")
    assert fields(0x1000,project)==["bill->paid +0x8 write32"]
    pe("48 85 c9 74 04 89 51 08 c3 c3")
    assert "bill" in str(query("--decompile=update",project)["lines"])
    labels.write_text("1000 u32 tier(Invoice* bill)\nInvoice+0 Customer* buyer\nCustomer+4 u16 grade\n")
    pe("48 89 c8 48 83 c0 10 8b 40 04 c3")
    assert fields()==["arg1+0x14 read32"]
    pe("8b 01 0f b7 51 02 89 41 08 c3")
    assert fields()==["arg1+0x0 read32 overlap","arg1+0x2 read16 overlap","arg1+0x8 write32"]
    pe("01 51 10 8b 41 10 c3")
    assert fields()==["arg1+0x10 read/write32"]
    pe("48 89 4c 24 08 48 8b 44 24 08 8b 40 04 c3")
    assert fields()==["arg1+0x4 read32"]
    pe("55 48 89 e5 48 89 7d f8 48 89 4d f0 48 8b 45 f0 8b 40 10 5d c3")
    assert fields()==["arg1+0x10 read32"]
    # Clang Win64 -O0: a frame may be anchored partway up a fixed
    # allocation. The scalar reload overwrites the original argument.
    allocation="55 48 83 ec 10 "
    prologue=allocation+"48 8d 6c 24 10 "
    save="48 89 4d f8 "
    end="48 83 c4 10 5d c3"
    _,at=pe("c3",prologue+save+"66 89 55 f6 66 8b 4d f6 48 8b 45 f8 66 89 48 02 "+end)
    assert fields(at)==["arg1+0x2 write16"]
    labels.write_text("1010 void set(Order* bill, u16 units)\nOrder+2 u16 quantity\n")
    assert fields(at,project)==["bill->quantity +0x2 write16"]
    labels.write_text("1010 void set(Order* bill, u16 units)\nOrder+2 u8 wrongQuantity\n")
    assert fields(at,project)==["bill+0x2 write16"]
    # A later reload also survives an input-field store, but only for
    # a private, unescaped slot of the exact pointer width.
    _,at=pe("c3",prologue+save+"89 55 f4 8b 4d f4 48 8b 45 f8 03 48 0c 89 48 0c "
            "48 8b 45 f8 8b 40 10 "+end)
    assert fields(at)==["arg1+0xc read/write32 write@+102b","arg1+0x10 read32"]
    reload="48 8b 45 f8 8b 40 04 "
    _,at=pe("c3",prologue.replace("ec 10","ec 18")+save+reload+end.replace("c4 10","c4 18"))
    assert fields(at)==["arg1+0x4 read32"]
    _,at=pe("c3",prologue+save+"48 89 55 f8 "+reload+end)
    assert fields(at)==["arg2+0x4 read32"]
    for slot,restore in (
            ("48 89 4d 00 ","48 8b 45 00 "), # matching slot above the allocation
            (save,"48 8b 45 f9 "),            # different displacement
            (save,"8b 45 f8 "),               # 32-bit reload
            (save,"66 8b 45 f8 ")):           # partial reload
        _,at=pe("c3",prologue+slot+restore+"8b 40 04 "+end)
        assert not fields(at),restore
    for setup,spill,extra in (
            (prologue,save,"c6 45 ff 00 "),             # one byte overlaps
            (prologue,save,"66 c7 45 f7 00 00 "),       # straddles lower boundary
            (prologue,save,"89 55 fa "),                # partial overwrite
            (prologue,save,"89 54 24 08 "),             # aliases via RSP
            (prologue,save,"48 8d 55 f8 "),             # address taken
            (prologue,save,"48 83 ec 08 48 83 c4 08 "), # changed RSP
            (prologue,save,"48 31 ed "),                # changed RBP
            (prologue,"89 4d f8 ",""),                  # narrow spill
            (allocation+"48 8d 6f 10 ",save,""),       # different base
            (allocation+"48 8d 6c 04 10 ",save,""),    # indexed
            (allocation+"67 48 8d 6c 24 10 ",save,""), # 32-bit address
            (allocation+"48 8d 6c 24 20 ",save,"")):   # outside allocation
        _,at=pe("c3",setup+spill+extra+reload+end)
        assert not fields(at),(setup,spill,extra,fields(at))
    # A confirmed root remains useful in ordinary explain even if an
    # explicit project is missing this member or gives the wrong width.
    # Check the instruction positions and the unmodified assembly too.
    signature="1010 void adjust(Order* bill, u32 delta, u64 other)\n"
    update="48 8b 45 f8 03 50 0c 89 50 0c "
    _,at=pe("c3",prologue+save+update+end)
    for member in ("","Order+12 u8 wrongTax\n"):
        labels.write_text(signature+member)
        text=query("--explain=adjust",project)["lines"][0]["text"]
        assert "edx+=[bill+12]" in text and "[bill+12]=edx" in text and "wrongTax" not in text,text
        assert query("--fields=adjust",project)["lines"]==[
            {"rva":0x1022,"text":"bill+0xc read/write32 write@+1025"}]
        assert query("--function-asm=1010",project)["lines"]==query("--function-asm=1010")["lines"]
    # Do not invent the original base through a changed frame, an
    # overwritten spill, a branch, a nested pointer or a derived address.
    for code,raw in (
            (prologue+save+"48 83 ec 08 48 83 c4 08 "+update+end,"[rax+12]"),
            (prologue+save+"89 55 fa "+update+end,"[rax+12]"),
            ("45 85 c0 74 03 4c 89 c1 03 51 0c 89 51 0c c3","[rcx+12]"),
            ("48 8b 01 03 50 0c 89 50 0c c3","[rax+12]"),
            ("48 8d 41 08 03 50 04 89 50 04 c3","[rax+4]"),
            ("42 03 54 81 0c 42 89 54 81 0c c3","[rcx+r8*4+12]")):
        pe("c3",code)
        text=query("--explain=adjust",project,"--native-limit=40")["lines"][0]["text"]
        assert raw in text and "[bill+" not in text and "wrongTax" not in text,text
    # Only a proven write at the same root, byte offset and width can
    # name a matching read. Overlapping accesses stay in registers.
    labels.write_text("1010 void adjust(Order* bill, u32 delta, Order* dest)\n")
    for code,write in (
            ("03 51 0c c3","ret"),                  # read only
            ("03 51 0c 66 89 51 0c c3","[rcx+12]=dx"),
            ("03 51 0c 66 89 51 0e c3","[rcx+14]=dx"),
            ("03 51 0c 89 51 10 c3","[bill+16]=edx"),
            ("03 51 0c 41 89 50 0c c3","[dest+12]=edx")):
        pe("c3",code)
        text=query("--explain=adjust",project)["lines"][0]["text"]
        assert "edx+=[rcx+12]" in text and "[bill+12]" not in text and write in text,text
    # Numeric interpretation comes from the instruction consuming this
    # memory operand. It does not assign a source type to the field.
    pe("f3 0f 59 01 f2 0f 58 41 08 0f 2e 41 04 66 0f 2f 41 10 c3")
    numeric=query("--fields=entry")["lines"]
    assert [(r["rva"],r["text"]) for r in numeric]==[
        (0x1000,"arg1+0x0 read32 f32 input to mulss"),
        (0x1004,"arg1+0x8 read64 f64 input to addsd"),
        (0x1009,"arg1+0x4 read32 f32 input to ucomiss"),
        (0x100d,"arg1+0x10 read64 f64 input to comisd")],numeric
    commands=b"fields entry 2\nnext\nasm @1 1\n"
    first,rest,raw=map(json.loads,subprocess.check_output(
        [exe,path,"--session-compact"],input=commands,env=env).splitlines())
    assert first["lines"]+rest["lines"]==numeric
    assert raw["lines"][0]["rva"]==0x1009 and "ucomiss" in raw["lines"][0]["text"]
    # Conversions report the source width, not that of the result.
    pe("f3 0f 5a 01 f2 0f 5a 49 08 f2 0f 2c 41 10 f3 48 0f 2c 41 18 c3")
    assert fields()==["arg1+0x0 read32 f32 input to cvtss2sd","arg1+0x8 read64 f64 input to cvtsd2ss",
                      "arg1+0x10 read64 f64 input to cvttsd2si","arg1+0x18 read32 f32 input to cvttss2si"]
    pe("c5 f2 59 01 c5 f3 58 41 08 c3")
    assert fields()==["arg1+0x0 read32 f32 input to vmulss","arg1+0x8 read64 f64 input to vaddsd"]
    pe("8b 01 f3 0f 59 01 48 63 01 c3")
    assert fields()==["arg1+0x0 read32 sign-extended to 64 @+1006; f32 input to mulss @+1002; other read"]
    # Plain transfers, integer inputs, packed vectors and overlapping
    # views are not scalar FP evidence. A project label takes precedence.
    pe("f3 0f 10 01 f2 0f 10 49 08 f2 0f 2a 51 10 f3 48 0f 2a 59 18 0f 58 61 20 c3")
    assert fields()==["arg1+0x0 read32","arg1+0x8 read64","arg1+0x10 read32",
                      "arg1+0x18 read64","arg1+0x20 read128"]
    pe("f3 0f 59 01 8b 41 02 c3")
    assert fields()==["arg1+0x0 read32 overlap","arg1+0x2 read32 overlap"]
    pe("f3 0f 59 01 c3")
    labels.write_text("1000 void check(Measure* sample)\nMeasure+0 u32 rawBits\n")
    assert fields(0x1000,project)==["sample->rawBits +0x0 read32"]
    pe("48 8b 41 10 48 89 51 10 c3")
    assert fields()==["arg1+0x10 read/write64 write@+1004"]
    pe("8b 44 91 08 c3")
    assert fields()==["arg1[rdx*4]+0x8 read32"]
    pe("48 85 d2 74 03 48 89 d1 8b 41 08 c3")
    assert fields()==["one of {arg1, arg2}+0x8 read32"]
    for code in ("48 85 d2 74 02 89 d1 8b 41 08 c3",    # one unproven base
                 "0f 1f 41 08 c3",                        # NOP with a memory encoding
                 "0f 18 49 08 0f ae 79 10 c3",            # PREFETCHT0 / CLFLUSH
                 "0f a3 51 08 c3",                        # signed BT index can select another word
                 "b1 00 8b 41 08 c3",                      # partial overwrite
                 "99 8b 42 08 c3",                         # CDQ destroys RDX
                 "67 8b 41 08 c3",                         # 32-bit address wrap
                 "48 89 4c 24 08 89 54 24 0a 48 8b 44 24 08 8b 40 04 c3", # partial slot overwrite
                 "48 89 4c 24 08 48 83 ec 20 48 8b 44 24 08 8b 40 04 c3", # changed frame
                 "64 8b 41 08 c3",                         # segment override
                 "48 8d 41 08 c3"):                        # address only
        pe(code)
        assert not fields(),(code,fields())

    # Two exits, with the same balanced ABI frame. Forced output and raw
    # assembly retain the original stack operations and the original RVAs.
    prefix="53 48 83 ec 20 "
    restore="48 83 c4 20 5b c3"
    two=prefix+"85 d2 74 09 8b 41 08 "+restore+" 8b 41 10 "+restore
    pe(two)
    compact=body()
    assert "rsp" not in compact and "push" not in compact and "pop" not in compact,compact
    assert compact.count("ret")==2 and "[rcx+8]" in compact and "[rcx+16]" in compact,compact
    for option in ("--decompile=entry","--function-asm=entry"):
        full=str(query(option,"--native-limit=80")["lines"])
        assert "push" in full and full.count("pop")==2 and "rsp" in full,full
    for case in (two.replace("74 09","74 07"),           # edge skips the restore
                 two[:-5]+"5f c3",                      # wrong saved register
                 prefix+"8b 44 24 10 "+restore,         # explicit stack use
                 prefix+"9c 58 8b 41 10 "+restore,      # implicit stack use and flags
                 prefix+"11 c0 89 01 "+restore,         # flags from the allocation
                 prefix+"8b 41 08 48 83 c4 28 5b c3"): # different stack size
        pe(case)
        text=body()
        assert "rsp" in text, (case,text)

    # The callee preserves RCX and computes a 32-bit result. The caller
    # reads the original pointer only after the call has completed.
    sub="8b 41 08 0f af 41 0c 2b 41 10 c3"
    wrapper="48 83 ec 28 e8 e7ffffff 8b 49 14 89 c2 29 c8 39 d1 ba 00 00 00 00 0f 43 c2 48 83 c4 28 c3"
    _,at=pe(sub,wrapper)
    text=body(at)
    assert "v0 = sub_1000(arg1)" in text and "v1 = mem32[arg1 + 20]" in text,text
    assert "return (v1 >= v0 ? 0 : u32(v0 - v1))" in text,text
    assert fields(at)==["arg1+0x14 read32"]
    labels.write_text("1000 u32 total(Invoice* bill)\n1010 u32 net(Invoice* bill)\nInvoice+20 u32 paid\n")
    typed=query("--explain=net","--project="+str(labels))["lines"][0]["text"]
    assert "v0 = total(bill)" in typed and "v1 = bill->paid" in typed,typed
    # EAX and the surviving pointer used at +1019 are distinct. Never
    # mistake an original parameter, field, or callee for a local ID.
    raw=query("--function-asm=net",project)["lines"]
    for arg,target,member,result,loaded in (
        ("v0","total","paid","v1","v2"),
        ("v1","total","paid","v0","v2"),
        ("v10","total","paid","v0","v1"),
        ("v0","arg1","v0","v1","v2"),
        ("v0","v1","v1","v2","v3"),
        ("bill","total","paid","v0","v1"),
    ):
        labels.write_text(f"1000 u32 {target}(Invoice* bill)\n1010 u32 net(Invoice* {arg})\n"
                          f"Invoice+20 u32 {member}\n")
        rows=[f"{result} = {target}({arg})", f"{loaded} = {arg}->{member}",
              f"return ({loaded} >= {result} ? 0 : u32({result} - {loaded}))"]
        reply=query("--explain=net",project)
        assert reply["lines"]==[{"rva":0x1014,"text":"\n".join(rows)}],reply
        if arg!="v0" or target!="total":
            continue
        assert query("--function-asm=net",project)["lines"]==raw
        assert {"rva":0x1019,"text":"v0->paid +0x14 read32"} in query("--fields=net",project)["lines"]
        for order in (["explain","decompile"],["decompile","explain"]):
            cmds=[mode+" net" for mode in order]+["explain net 1","next","asm @1 1","explain net"]
            out=subprocess.check_output([exe,path,"--session",project],env=env,timeout=30,
                                        input=("\n".join(cmds)+"\n").encode())
            x,y,one,two,asm,again=map(json.loads,out.splitlines())
            answers=dict(zip(order,(x,y)))
            assert answers["explain"]["lines"]==again["lines"]==reply["lines"]
            assert answers["decompile"]["lines"]==[{"rva":0x1014,"text":";\n".join(rows)+";"}]
            assert one["lines"]==[{"rva":0x1014,"text":rows[0]}] and one["next_skip"]==1,one
            assert two["lines"]==[{"rva":0x1019,"text":rows[1]}] and two["next_skip"]==2,two
            assert asm["lines"][0]["rva"]==0x1019,asm
    for callee,caller in (
        ("8b 41 08 31 c9 c3",wrapper),                     # clobbered pointer
        ("8b 41 08 89 41 14 c3",wrapper),                  # callee writes through pointer
        (sub,wrapper.replace("c4 28","c4 20")),            # unbalanced RSP
        (sub,wrapper.replace("8b 49 14","8b 4c 24 28")),   # local stack read
        ("8b 42 08 c3",wrapper),                           # unobserved first input
    ):
        _,address=pe(callee,caller)
        assert "v0 = " not in body(address),(callee,caller,body(address))

    # Empty wrappers can forward their input in another register. Validate
    # both the adjusted field and the instruction that actually dereferenced
    # it. Local fields above always take precedence over this one-hop view.
    labels.write_text("1000 load\n1010 i32 read(Invoice* bill)\nInvoice+20 i32 paid\n")
    for transfer in ("e9 e7ffffff","e8 e7ffffff c3"):
        _,at=pe("8b 42 04 c3","48 8d 51 10 "+transfer)
        answer=query("--fields=read",project)
        assert answer["lines"]==[{"rva":0x1000,"text":"bill->paid +0x14 read32"}],answer
        assert "possible callee accesses via load at +0x1014" in answer["scope"],answer
        assert fields(at)==["arg1+0x14 read32"]
        answers=list(map(json.loads,subprocess.check_output([exe,path,"--session",project],
                    input=b"explain read\nfields read\nasm @1 1\nfields read\n",env=env).splitlines()))
        assert answers[1]==answers[3] and answers[2]["lines"][0]["rva"]==0x1000,answers
    _,at=pe("8b 42 04 c3","48 89 ca b2 01 e9 e6ffffff")
    assert not fields(at)
    _,mid,at=pe("8b 41 04 c3","e9 ebffffff","e9 ebffffff")
    assert fields(mid)==["arg1+0x4 read32"] and not fields(at)
    _,at=pe("8b 41 04 c3","48 83 c1 08 eb ea")
    assert fields(at)==["arg1+0xc read32"],fields(at)
    _,at=pe("90 8b 41 04 c3","48 83 c1 08 eb eb")
    assert not fields(at)
    _,at=pe("8b 41 04 c3","85 d2 74 05 e9 e7ffffff 48 89 d1 e9 dfffffff")
    # Both rows refer to the same callee instruction but to different
    # caller objects. Only identical accesses may share the first site.
    assert fields(at)==["arg1+0x4 read32 via +0x1014","arg2+0x4 read32 via +0x101c"],fields(at)
    _,_,at=pe("8b 41 04 c3","8b 51 04 c3","85 d2 75 05 e9 d7ffffff e9 e2ffffff")
    assert fields(at)==["arg1+0x4 read32 via +0x1024 x2"],fields(at)
    _,at=pe("8b 41 04 c3","ff d2 c3")
    assert not fields(at)
    # The second routine inspects a new object from a factory. Calling it
    # from the third does not make that object a field of the wrapper input.
    pe("c3","e8 ebffffff 8b 40 04 c3","e9 ebffffff")
    labels.write_text("1000 Item* factory()\n1010 u32 inspect()\n1020 u32 wrap(Item* item)\nItem+4 u32 value\n")
    assert any("->value" in s for s in fields(0x1010,project))
    assert not fields(0x1020,project)
    # No unbounded secondary discovery and no silent partial result.
    _,at=pe("90 "*400+"8b 41 04 c3","e9 5bfeffff")
    assert at==0x11a0
    answer=query("--fields=11a0")
    assert not answer["lines"] and "callee budget" in answer["scope"],answer

    # A table base formed with a RIP-relative LEA, followed by a masked
    # index derived from a field. No static substitution of the table data.
    data=image()
    code=bytes.fromhex("48 8d 15 f90f0000 0f b7 41 14 83 e0 3f 0f b6 04 02 c3")
    data[0x200:0x200+len(code)]=code
    path.write_bytes(data)
    table=body()
    assert "image+0x2000" in table and "mem16[arg1 + 20]" in table and "& 63" in table and "mem8[" in table,table
    struct.pack_into("<i",data,0x203,0x7fffffff)
    path.write_bytes(data)
    assert "return mem8[" not in body()

    # A real data symbol is directly queryable. Its spelling cannot be
    # rewritten as a formal parameter in a generated expression.
    data=elf()
    data[0x200:0x208]=bytes.fromhex("0f b6 05 f90f0000 c3")
    path.write_bytes(data)
    assert body()=="return mem8[&sym:currency]",body()
    name=data.find(b"currency\0")
    assert name>0
    data[name:name+5]=b"arg1\0"
    path.write_bytes(data)
    labels.write_text("1000 u32 check(Item* item)\n")
    assert "mem8[&sym:arg1]" in str(query("--explain=check",project))
    data[name:name+5]=b"x+y1\0"
    path.write_bytes(data)
    assert "image+0x2000" in str(query("--decompile=entry")["lines"])
    assert "x+y1" not in body()

    for data,offset,rva in ((elf(),0x220,0x1020),(macho(),0x320,0x320)):
        data[offset:offset+4]=bytes.fromhex("8b 47 08 c3")
        path.write_bytes(data)
        assert fields(rva)==["arg1+0x8 read32"]
        data[offset:offset+4]=bytes.fromhex("0f be 07 c3")
        path.write_bytes(data)
        assert fields(rva)==["arg1+0x0 read8 sign-extended to 32"]


def check_first_iteration_accesses(exe, root):
    from test_native_large_fields import elf as fixture

    # The first physical access has a definite address only if entered.
    # Preserve both sides of an actual A5 even when they share a pointer.
    cases = (
        ('gmp', '48 8d 04 f7 48 8b 10 4c 8d 40 08 48 85 d2 75 0d 90 49 8b 10 49 83 c0 08 48 85 d2 74 f4 48 89 d0 c3', 17),
        ('gmp', '85 c9 74 10 48 8d 04 f7 48 8b 10 4c 8d 40 08 48 85 d2 75 0c 49 8b 10 49 83 c0 08 48 85 d2 74 f4 48 89 d0 c3', None),
        ('gmp', '48 8d 04 f7 48 8b 10 4c 8d 40 08 4d 89 d0 48 85 d2 75 0c 49 8b 10 49 83 c0 08 48 85 d2 74 f4 48 89 d0 c3', None),
        ('gmp', '48 8d 04 f7 48 8b 10 4c 8d 40 08 48 85 d2 75 0b 41 8b 10 49 83 c0 08 85 d2 74 f5 48 89 d0 c3', None),
        ('gmp', '48 8d 04 f7 48 8b 10 4c 8d 40 08 45 89 d0 48 85 d2 75 0c 49 8b 10 49 83 c0 08 48 85 d2 74 f4 48 89 d0 c3', None),
        ('tcl', '48 8b 76 10 48 8b 7f 18 85 d2 7e 07 90 a5 83 ea 01 7f fa fc c3', 13),
        ('tcl', '48 8b 76 10 48 89 f7 85 d2 7e 07 90 a5 83 ea 01 7f fa fc c3', 12),
        ('tcl', '48 8b 76 10 48 8b 7f 18 85 c9 7c 05 85 d2 7e 07 90 a5 83 ea 01 7f fa fc c3', None),
        ('tcl', '48 8b 76 10 4c 89 d7 85 d2 7e 07 90 a5 83 ea 01 7f fa fc c3', None),
        ('tcl', '48 8b 76 10 48 8b 7f 18 85 d2 7e 08 90 f3 a5 83 ea 01 7f f9 fc c3', None),
        ('tcl', '48 8b 76 10 48 8b 7f 18 85 d2 7e 08 90 67 a5 83 ea 01 7f f9 fc c3', None),
        ('tcl', '48 8b 76 10 48 8b 7f 18 fd 85 d2 7e 07 90 a5 83 ea 01 7f fa fc c3', 14),
    )
    path=root/"initial-access.elf"
    for kind,encoded,off in cases:
        path.write_bytes(fixture(bytes.fromhex(encoded)))
        for mode in ("--session","--session-compact"):
            raw=subprocess.check_output([exe,path,mode,"--gpu=off"],timeout=20,
                             input=b"fields 3000 24\nfunction-asm 3000 24\n").splitlines()
            fields,assembly=map(json.loads,raw)
            found=[r for r in fields["lines"] if "first iteration (if entered)" in r["text"]]
            assert len(found)==int(off is not None), (encoded,fields)
            if off is not None:
                row=found[0]
                assert row["rva"]==0x3000+off and any(a["rva"]==row["rva"] for a in assembly["lines"]), (row,assembly)
                if kind=="tcl":
                    assert "read32;" in row["text"] and "write32" in row["text"],row
                else:
                    assert "+0x8 read64" in row["text"],row
                assert len(fields["lines"])>=2,fields


def check_masked_cold_keeps_live_store_sites(exe, root):
    from test_native_large_fields import elf as fixture

    template="48 8d 4e 05 4c 8d 46 08 89 f8 83 e0 {mask} 83 f8 10 74 08 77 11 41 88 78 03 eb 07 41 c6 40 03 32 eb 00 c6 01 7a c3 83 f8 14 75 07 41 c6 40 {disp} 51 eb f0 48 8d 4e 02 eb ea"
    path=root/"masked-cold-join.elf"
    for mask,disp,narrowed in (("14","03",True),("15","03",False),("14","04",True)):
        path.write_bytes(fixture(bytes.fromhex(template.format(mask=mask,disp=disp))))
        for mode in ("--session","--session-compact"):
            out=subprocess.check_output([exe,path,mode,"--gpu=off"],timeout=20,
                                        input=b"fields 3000 24\nfunction-asm 3000 40\n")
            fields,raw=map(json.loads,out.splitlines())
            texts=[r["text"] for r in fields["lines"]]
            assert any("arg2+0x5" in x and "write8" in x for x in texts),fields
            assert any("one of {arg2+0x2, arg2+0x5}" in x for x in texts)==(not narrowed),fields
            anchors=[r for r in fields["lines"] if "observed imm-store sites" in r["text"]]
            assert len(anchors)==int(mask=="14" and disp=="03"),fields
            if anchors:
                assert anchors[0]["text"]=="arg2+0xb write8; observed imm-store sites 0x32@+301a 0x51@+302a",anchors
            assert {(0x301a,"0x32"), (0x302a,"0x51")} <= {
                  (r["rva"],r["text"].split()[-1]) for r in raw["lines"]},raw


def check_first_arrival_zero_index_read(exe, root):
    from test_native_large_fields import elf

    def fixture(bits, variant):
        code = bytearray()
        labels, jumps = {}, []
        def emit(h):
            code.extend(bytes.fromhex(h))
        def at(k):
            labels[k] = len(code)
        def jump(m, k):
            code.extend((m,0))
            jumps.append((len(code)-1,k))
        emit("f3 0f 1e fa 48 8b 37 48 8b 4f 08 4c 8b 4f 10 48 85 f6")
        jump(0x74,"success")
        emit("48 85 c9")
        jump(0x74,"success")
        if variant == "read cap":
            emit("4c 8b 5f 20")  # an old, definite read unrelated to the loop proof
        at("load")
        emit("48 8b 7f 18 45 31 d2")
        if variant == "different writers":
            emit("4d 85 c9")
            jump(0x74,"alternate")
            emit("45 31 c0")
            jump(0xeb,"joined")
            at("alternate")
            emit("45 29 c0")
            at("joined")
        elif variant == "partial outer":
            emit("45 30 c0")
        elif variant == "different value":
            emit("41 b8 01 00 00 00")
        elif variant == "copy":
            emit("41 b8 00 00 00 00")
        else:
            emit("45 31 c0")
        emit("66 0f ef c0")
        at("outer")
        if variant == "copy":
            emit("90 4e 8d 1c c7" if bits==64 else "90 4e 8d 1c 87")
            emit("4c 89 da")  # Consume the very same LEA definition through a copy.
        else:
            emit("4a 8d 14 c7" if bits==64 else "4a 8d 14 87")
        if variant == "partial inner": emit("30 c0")
        elif variant == "copy": emit("b8 00 00 00 00")
        else: emit("31 c0")
        if variant == "overwritten base": emit("30 f6")
        at("inner")
        if variant == "read cap":
            for k in range(9):
                emit(f"66 0f 2e 44 c2 {8*(k+1):02x}")  # nine actual m64 reads
        else:
            emit("66 0f 2e 04 c2" if bits==64 else "0f 2e 04 82")
        jump(0x7a,"failure")
        jump(0x74,"advance")
        at("failure")
        emit("31 c0 c3")
        at("advance")
        emit("48 83 c0 01 48 39 c1")
        jump(0x75,"inner")
        emit("49 83 c2 01 4d 01 c8 49 39 f2")
        jump(0x75,"outer")
        at("success")
        emit("b8 01 00 00 00 c3")
        for pc,k in jumps:
            d=labels[k]-pc-1
            assert -128<=d<128
            code[pc]=d&255
        return elf(code),0x3000+labels["load"],0x3000+labels["inner"]

    path=root/"first-arrival-index.elf"
    env=dict(os.environ,DFA_CACHE=str(root/"cache"))
    cases=((64,"natural",1),(32,"copy",1),(64,"different writers",0),
           (64,"partial outer",0),(64,"partial inner",0),(64,"overwritten base",0),
           (64,"different value",0),(64,"read cap",8))
    for bits,variant,witnesses in cases:
        data,load,reader=fixture(bits,variant)
        path.write_bytes(data)
        for mode in ("--session","--session-compact"):
            def run(*q):
                out=subprocess.check_output([exe,path,mode,"--gpu=off"],timeout=20,env=env,
                                            input=("".join(s+"\n" for s in q)).encode())
                return list(map(json.loads,out.splitlines()))
            fields,assembly,ordinary,repeat=run("fields 3000 32","function-asm 3000 64",
                                                  "explain 3000","fields 3000 32")
            assert fields["lines"]==repeat["lines"] and not fields["limited"],(variant,fields,repeat)
            old_count=5 if variant=="read cap" else 4
            assert len(fields["lines"])==old_count+witnesses,(variant,fields)
            old=fields["lines"][:old_count]
            assert [l["text"] for l in old[:3]]==[
                "arg1+0x0 read64","arg1+0x8 read64","arg1+0x10 read64"],fields
            assert "first pass, if entered" not in str(ordinary),ordinary
            machine=[l for l in assembly["lines"] if l["text"].startswith("ucomisd " if bits==64 else "ucomiss ")]
            assert len(machine)==(9 if variant=="read cap" else 1) and machine[0]["rva"]==reader,assembly
            expected=[]
            for j in range(witnesses):
                delta=8*(j+1) if variant=="read cap" else 0
                expected.append((machine[j]["rva"],f"*(arg1+0x18)+0x{delta:x} read{bits} "
                                                   f"load@+0x{load:x} (first pass, if entered)"))
            assert [(l["rva"],l["text"]) for l in fields["lines"][old_count:]]==expected,(variant,fields)
            if witnesses:
                cursor=12 if variant=="read cap" else old_count
                first,tail=run(f"fields 3000 {cursor}","next")
                assert first["limited"] and first["next_skip"]==cursor and not tail["limited"],(first,tail)
                assert first["lines"]+tail["lines"]==fields["lines"],(first,tail,fields)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_first_arrival_zero_index_read(Path(sys.argv[1]).resolve(),Path(tmp))
        check_first_iteration_accesses(Path(sys.argv[1]).resolve(),Path(tmp))
        check_masked_cold_keeps_live_store_sites(Path(sys.argv[1]).resolve(),Path(tmp))
        check(Path(sys.argv[1]).resolve(),Path(tmp))
    print("[PASS] field evidence, typed dereferences, call results and static tables")
