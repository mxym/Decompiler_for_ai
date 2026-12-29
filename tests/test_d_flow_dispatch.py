"""Static transfer, selector and finite-state proofs over synthetic images."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_origin_joins import session
from test_native_paths import expected, reconstruct
from test_native_query import program
from test_native_state_dispatch import listing, machine, query
from test_native_switch_forms import fixture


def threaded(count, arm, counter):
    # One table address at entry, a fresh byte in every handler. Entry
    # dispatch is independently recoverable even if a back edge is bad.
    lea, jump = ("488d0d", "ff24c1") if counter else ("488d1d", "ff24c3")
    dispatch = bytes.fromhex("0fb606 " + jump)
    body = bytearray.fromhex(lea + "00000000") + dispatch
    targets, sites = [], [0x100a]
    for i in range(count):
        targets.append(0x1000 + len(body))
        if i+1 == count:
            body.append(0xc3)
            break
        if not i:
            body += bytes.fromhex(arm)
        body += dispatch
        sites.append(0x1000 + len(body) - 3)

    data, _ = program([body])
    base, = struct.unpack_from("<Q", data, 0x98 + 24)
    pdata, = struct.unpack_from("<I", data, 0x98 + 136)
    struct.pack_into("<i", data, 0x203, pdata + 16 - 0x1007)
    struct.pack_into("<I", data, len(data) - 4, pdata + 12)
    data += bytes((1, 0, 0, 0))
    for i in range(256):
        data += struct.pack("<Q", base + targets[i % count])
    for at in (0x98+240+48, 0x98+240+56):
        struct.pack_into("<I", data, at, 16 + 8*256)
    return data, sites, targets


def byte_dispatch(exe, path):
    # One branch can invalidate a previously observed table address.
    # LOOP writes RCX even when taken and fall-through converge.
    for count, arm, counter, valid in (
            (4, "", False, True), (64, "90 "*48, False, True),
            (4, "7402 9090", False, True), (4, "7402 b301", False, False),
            (4, "4889d9 4889cb", False, True), (4, "89db", False, False),
            (4, "b701", False, False), (4, "0f44d9", False, False),
            (4, "7403", False, False),   # branch bypasses the byte load
            (4, "7401 6690", False, False),  # branch into the NOP
            (4, "e200", False, True), (4, "e200", True, False)):
        data, sites, targets = threaded(count, arm, counter)
        path.write_bytes(data)
        commands = ["function-asm entry 256", f"xref {targets[-1]:x} 256", f"explain {sites[1]:x}[255] 1"]
        errors = [] if valid else [f"no switch table recovered at +0x{sites[1]:x}"]
        for compact in (False, True):
            answers = session(exe, path, *commands, compact=compact, errors=errors)
            replay = session(exe, path, *reversed(commands), compact=compact, errors=errors)
            assert answers == replay[::-1], (arm, counter, answers, replay)
            page, refs, selected = answers
            assert ("partial" not in page["scope"]) == valid, (arm, page)
            edges = [row["rva"] for row in refs["lines"] if row["text"] == "indirect-jump"]
            assert edges == (sites if valid else sites[:1]), (arm, refs)
            if valid:
                assert selected["lines"][0]["rva"] == targets[255 % count], selected


def selector_windows(exe, path):
    # The guard and reload refer to the same [RDX+64] unless a scheduled
    # write changes its base. The table deliberately aliases slots 0 and 2.
    def table(prefix, guarded):
        code = bytearray(prefix) + bytes.fromhex("4c8d05")
        code += struct.pack("<i", 0x1000 - len(code) - 4)
        code += bytes.fromhex("49630488 4c01c0 ffe0")
        after = 0x1000 + len(code)
        slots = (0x1048 if guarded else after, 0x1050, 0x1048)
        data = fixture(code + b"\xc3")
        struct.pack_into("<iii", data, 0x400, *(ip - 0x2000 for ip in slots))
        path.write_bytes(data)
        return f"explain {after-2:x}[*] 128", slots

    for op, same in (("6698", True), ("98", True), ("4898", True), ("b401", True),
                     ("6699", False), ("99", False), ("4899", False), ("b601", False),
                     ("b201", False), ("6689c2", False), ("0f44d3", False),
                     ("87c2", False), ("f7eb", False), ("f6e3", True), ("f6ea", True),
                     ("66f7eb", False), ("f7e1", False), ("48f7ea", False),
                     ("c4e2fbf6d1", False), ("c4e2ebf6c1", False), ("c4e2fbf6ca", True)):
        # Seven fixed instructions. Put the write at either end of the
        # remaining 25 positions, then move the guard just out of range.
        write = bytes.fromhex(op)
        for pad, front in ((24, False), (24, True), (25, False)):
            gap = b"\x90" * pad
            prefix = bytes.fromhex("837a4002 773a") + (write+gap if front else gap+write)
            cases, expected_slots = table(prefix + bytes.fromhex("8b4a40"), True)
            cold, slots, warm = query(exe, path, ["explain entry 128", cases, "explain entry 128"])
            assert cold == warm and [v["rva"] for v in slots["lines"]] == list(expected_slots), (op, slots)
            closed = same and pad == 24
            assert ("switch (" in listing(cold)) == closed, (op, cold)
            assert ("unresolved indirect jump" in cold["scope"]) != closed, (op, cold)

    # A hidden result through RAX or RDX must invalidate that address.
    # A read of the same register without a write is harmless.
    for base in (0, 2, 3, 6):
        for op, killed in (("f6eb", {0}), ("48f7e1", {0, 2}), ("f7e9", {0, 2}),
                           ("c4e273f6c3", {0, 1})):
            prefix = bytes((0x83, 0x78+base, 0x40, 2, 0x77, 0x3a))
            reload = bytes((0x8b, 0x48+base, 0x40))
            table(prefix + bytes.fromhex(op) + reload, True)
            page, = query(exe, path, ["explain entry 128"])
            assert ("switch (" in listing(page)) == (base not in killed), (op, base, page)
            assert ("unresolved indirect jump" in page["scope"]) == (base in killed), (op, base, page)

    # The short proof stops at the string or exchange operation. Only
    # a preserved DEC of an unknown input may seed extra decoding roots.
    for before, after, valid in (("", "4893", True), ("0fb70a", "a5", True),
                                 ("", "4891", False), ("", "f3a5", False),
                                 ("", "0fa2", False), ("31c9", "4893", False)):
        table(bytes.fromhex(before + " ffc9 " + after), False)
        page, asm = query(exe, path, ["explain entry 128", "function-asm entry 128"])
        assert "unresolved indirect jump" in page["scope"] and "switch (" not in listing(page), page
        assert (0x1050 in {v["rva"] for v in asm["lines"]}) == valid, (before, after, asm)


def selector_bases(exe, path):
    # Move the same clobber across the boundary of the 32-operation
    # suffix. The table address must survive at the load and the ADD.
    for lea, load, add, clobbers in (
            ("488d1d", "4863048b", "4801d8", {"b701", "4887d3", "0fa2"}),
            ("488d15", "4863048a", "4801d0", {"99", "4887d3", "0fa2", "ffd6"})):
        for change in ("90", "b701", "4887d3", "0fa2", "99", "ffd6", "7507"):
            bypass = change == "7507"
            for early in (True, False) if not bypass else (True,):
                code = bytearray.fromhex("7507" if bypass else "")
                code += bytes.fromhex(lea)
                code += struct.pack("<i", 0x1000 - len(code) - 4)
                write = b"" if bypass else bytes.fromhex(change)
                gap = b"\x90" * 28
                code += write+gap if early else gap+write
                code += bytes.fromhex("83f902")
                code += bytes([0x77, 0x40 - len(code) - 2])
                code += bytes.fromhex("89c9 " + load + " " + add + " ffe0")
                data = fixture(code)
                struct.pack_into("<iii", data, 0x400, -0xfb8, -0xfb0, -0xfb8)
                path.write_bytes(data)
                commands = ["explain entry 128", "function-asm entry 128"]
                first, other = query(exe, path, commands)
                assert [other, first] == query(exe, path, commands[::-1])
                closed = not bypass and change not in clobbers
                assert ("switch (" in listing(first)) == closed, (lea, change, early, first)
                assert ("unresolved indirect jump" in first["scope"]) != closed, first
                assert ("alternate entry" in first["scope"]) == bypass, first


def flags_machine(seed, variant):
    # Rebuild the selector against the original graph. All the arms
    # and business predicates keep their generated bytes.
    body, graph, labels, keys = machine(seed, "compare")
    order = sorted(range(len(keys)), key=keys.__getitem__)
    first = order.pop(0)
    begin = labels["header"]
    end = labels["default"]
    jumps = []
    code = bytearray()

    def branch(opcode, arm):
        code.extend(bytes.fromhex("0f"+opcode))
        jumps.append((len(code), labels[arm]))
        code.extend(bytes(4))

    def word(value):
        return struct.pack("<I", value & 0xffffffff)

    compare = bytes.fromhex("4181fa")
    if variant in ("carry", "unknown", "not"):
        if variant != "unknown":
            code.extend(compare+word(keys[order[0]]))
        code.extend(bytes.fromhex("41f7d2 41f7d2" if variant == "not" else "41ffc2 41ffca"))
        branch("82", first)  # JB, CF must survive both updates
    elif variant in ("neg", "overflow", "add"):
        # ADD wraps only at the maximum. NEG sets CF except for
        # zero, and OF only for the signed minimum.
        if variant == "add":
            order.insert(0, first)
            first = order.pop()
        shift = (0x80000000 if variant == "overflow" else 0)-keys[first]
        code.extend(bytes.fromhex("4181c2")+word(shift))
        keys = [k+shift for k in keys]
        if variant != "add":
            code.extend(bytes.fromhex("41f7da"))
            keys = [-k for k in keys]
        branch({"neg": "83", "overflow": "80", "add": "82"}[variant], first)
    elif variant == "parity":
        order.insert(0, first)
        while len(order) > 2:
            i = order.pop()
            code.extend(compare+word(keys[i]))
            branch("84", i)
        first = order.pop(0)
        x = keys[order[0]]-keys[first]
        assert bin(x & 255).count("1") % 2  # JP singles out zero here
        code.extend(compare+word(keys[first]))
        branch("8a", first)
    elif variant == "extend":
        body[-1:] = bytes.fromhex("31c0 c3")
        code.extend(compare+word(keys[first]))
        code.extend(bytes.fromhex("4489d0 0f94c4 0fb6c4 85c0"))  # SETZ AH then MOVZX EAX,AH
        branch("85", first)
    elif variant in ("ah", "al", "live"):
        # SETZ replaces just one byte of the next key. A live result
        # in EAX at RET would also expose this dispatcher to its caller.
        if variant != "live":
            body[-1:] = bytes.fromhex("31c0 c3")
        code.extend(bytes.fromhex("4489d0"))
        high = variant != "al"
        compare = b"\x3d"
        code.extend(compare+word(keys[first]))
        code.extend(bytes.fromhex("0f94c4 84e4" if high else "0f94c0 84c0"))
        keys = [k & ~(0xff << (8 if high else 0)) for k in keys]
        assert len(keys) == len(set(keys))
        branch("85", first)
    for i in order:
        code.extend(compare+word(keys[i]))
        branch("84", i)
    delta = len(code)-(end-begin)
    for offset, target in jumps:
        struct.pack_into("<i", code, offset, target+delta-begin-offset-4)
    body[begin:end] = code
    struct.pack_into("<i", body, labels["next"]+delta+1, begin-(labels["next"]+delta+5))
    return body, graph


def state_dispatch(exe, path):
    variants = ("carry", "unknown", "not", "neg", "overflow", "add", "parity", "ah", "al", "extend", "live")
    cases = [(variant, *flags_machine(seed, variant)) for variant in variants for seed in (0, 1)]
    image, ips = program([body for _, body, _ in cases])
    path.write_bytes(image)
    commands = [f"explain rva:{ip:x} 4096" for ip in ips]
    for (variant, _, graph), page in zip(cases, query(exe, path, commands)):
        text = listing(page)
        if variant in ("unknown", "live"):
            assert "r10d" in text and ("ah=" if variant == "live" else "r10d++") in text, text
            continue
        if variant in ("ah", "al", "extend"):
            rows = text.splitlines()
            assert sum(row.strip() == "eax=0" for row in rows) == 1, text
            text = "\n".join(row for row in rows if row.strip() != "eax=0")
        assert reconstruct(text) == expected(graph, set()), (variant, text)


def state_limits(exe, path):
    # Recovery follows the two transition jumps back to the dispatcher.
    # The compare path then tests two instructions per key. The table
    # path keeps the seed plus seven verified selector operations.
    cases = []
    for seed in (0, 1):
        for form in ("compare", "subtract", "table"):
            for excess in (0, 1):
                body, graph, labels, _ = machine(seed, form)
                used = 2 + (8 if form == "table" else 2*len(graph))
                count = 96-used+excess
                head = labels["header"]
                body[head:head] = b"\x90"*count
                jump = labels["next"]+count
                struct.pack_into("<i", body, jump+1, head-jump-5)
                cases.append((body, graph, excess))
    image, ips = program([body for body, _, _ in cases])
    path.write_bytes(image)
    commands = [f"explain rva:{ip:x} 4096" for ip in ips]
    pages = query(exe, path, commands)
    assert pages == query(exe, path, commands[::-1])[::-1]
    for (_, graph, excess), page in zip(cases, pages):
        text = listing(page)
        if excess:
            assert "r10d=" in text and "while (true)" in text, text
        else:
            assert reconstruct(text) == expected(graph, set()), text


def state_calls(exe, path):
    # The private state word is [caller rsp+4,+8). The pushed return
    # address shifts the callee's view of that interval by eight bytes.
    body, _, labels, _ = machine(4, "stack", "call", "cmov")
    overwrite = bytes.fromhex("41ba 00000000 41bb 00000000 c3")
    for access, independent in (("8b442408", True), ("8b442410", True),
                                ("8b442409", False), ("8944240f", False),
                                ("4889e0", False), ("6a0058", False)):
        image, (entry, helper) = program([body, bytes.fromhex(access) + overwrite])
        assert helper == entry+labels["helper"]
        path.write_bytes(image)
        commands = ["explain entry 4096", "calls entry 4096", "explain entry 4096"]
        cold, calls, warm = query(exe, path, commands)
        assert cold == warm and ("[rsp+4]" not in listing(cold)) == independent, (access, cold)
        assert [r["rva"] for r in calls["lines"]] == [entry+labels["call"]], calls


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(sys.argv[1]).resolve()
        byte_dispatch(exe, Path(temp) / "threaded.dll")
        selector_windows(exe, Path(temp) / "selector.dll")
        selector_bases(exe, Path(temp) / "bases.dll")
        state_dispatch(exe, Path(temp) / "states.dll")
        state_limits(exe, Path(temp) / "limits.dll")
        state_calls(exe, Path(temp) / "calls.dll")
