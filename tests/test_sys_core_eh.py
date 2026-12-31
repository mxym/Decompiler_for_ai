"""Exception metadata and control effects on independent PE64 fixtures."""

import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import direct
from test_native_callsite import run, text
from test_native_seh import cpp_invoice, delegate, gnu_invoice, invoice, nested_cpp
from test_native_throw_flow import branch, fixture


def state_tree(count, chain=False):
    # Both try order and unwind-tree order use the same PC map. Holes
    # (state -1), empty actions and equal change PCs have distinct meanings.
    data = cpp_invoice(3)
    start = 0x1100
    parents = []
    changes = []
    table = 0x2200
    pcs = table+count*8
    tries = pcs+count*16
    clause = tries+count*20
    assert clause+20 < 0xb000 and start+count*2 < 0x2000
    data.extend(bytes(0x9000-0x200))
    for i in range(count):
        parent = i-1 if chain or not i else (i-1)//2
        parents.append(parent)
        struct.pack_into("<iI", data, table-0x1c00+8*i, parent, 0x10b0 if i%11 else 0)
        pc = start+i*2
        if i%23 == 2:
            changes.append((pc, 0))
        state = i if chain else (i*31) % count if i%7 else -1
        changes.append((pc, state))
        struct.pack_into("<5I", data, tries-0x1c00+20*i, i, i, i+1, 1, clause)
    struct.pack_into("<5I", data, clause-0x1c00, 0x40, 0, 0, 0x1050, 0)
    for i, (pc, state) in enumerate(changes):
        struct.pack_into("<Ii", data, pcs-0x1c00+8*i, pc, state)
    struct.pack_into("<7I", data, 0x450, 0x19930522, count, table, count, tries, len(changes), pcs)
    data[0x400:0x40c] = data[0x40c:0x418]
    struct.pack_into("<3I", data, 0x40c, start, start+2*count, 0x2040)
    struct.pack_into("<I", data, 0x98+16, start)
    struct.pack_into("<I", data, 0x98+56, 0xb000)
    struct.pack_into("<IIII", data, 0x98+240+8, 0x1000, 0x1000, 0x1000, 0x200)
    struct.pack_into("<IIII", data, 0x98+240+40+8, 0x9000, 0x2000, 0x9000, 0x1200)
    data[0x400:0x400] = b"\x90"*0xe00
    return data, parents, dict(changes)


def check_state_tree(exe, path):
    for chain in (False, True):
        data, parents, changes = state_tree(540, chain)
        path.write_bytes(data)
        # Follow actual parent links for the oracle, independent of
        # preorder, range coalescing and descriptor sorting.
        points = list(changes)
        if chain:
            points = points[::43]+points[-2:]
        commands = ["handlers entry 4096"]+[f"handlers pc:{pc+1:#x} 4096" for pc in points]
        full, *rows = run(exe, path, commands)
        assert not full["limited"] and "exhausted" not in text(full), full["scope"]
        assert len(full["lines"]) == sum(1+(i%11 != 0) for i in range(len(parents)))
        for pc, result in zip(points, rows):
            s = changes[pc]
            body = result["lines"]
            if s < 0:
                assert not body, (pc, result)
                continue
            assert body[0]["rva"] == 0x1050 and f"try state {s};" in body[0]["text"], (pc, body[0])
            expected = []
            while s >= 0:
                if s%11:
                    expected.append(s)
                s = parents[s]
            assert [int(row["text"].split("unwind state ")[1].split()[0])
                    for row in body[1:]] == expected[::-1], (pc, result)
            assert all(row["rva"] == 0x10b0 for row in body[1:])


def wide_catch(version, mode):
    # A real conditional fan-out, a long fall-through and a common
    # rethrow helper. Reaching the same transfer via another input matters.
    data = nested_cpp(version)
    start = 0x3000
    code = bytearray.fromhex("40 55 48 83 ec 20")
    edges = []
    for i in range(132):
        code += bytes.fromhex("81 f9") + struct.pack("<I", i)
        code += bytes.fromhex("0f 84 00 00 00 00")
        edges.append(len(code))
    code.extend(b"\x90"*(17000 if mode == "over" else 1700))
    code += bytes.fromhex("33 d2 33 c9")
    call = len(code)
    code += b"\xff\x15"+struct.pack("<i", 0x2148-start-call-6)
    calls = [start+call]
    for i, pos in enumerate(edges):
        struct.pack_into("<i", code, pos-4, len(code)-pos)
        if mode != "mixed" or i:
            code += bytes.fromhex("33 d2 33 c9")
        if mode == "separate":
            pc = start+len(code)
            calls.append(pc)
            code += b"\xff\x15"+struct.pack("<i", 0x2148-pc-6)
        else:
            code += b"\xe9"+struct.pack("<i", call-len(code)-5)
    struct.pack_into("<H", data, 0x86, 3)
    struct.pack_into("<I", data, 0x98+56, start + ((len(code)+4095)&~4095))
    size = (len(code)+511)&~511
    struct.pack_into("<8sIIII12xI", data, 0x98+240+80, b".catch", len(code), start,
                     size, len(data), 0x60000020)
    struct.pack_into("<I", data, 0x98+140, 36)
    struct.pack_into("<III", data, 0x418, start, start+len(code), 0x20c0)
    struct.pack_into("<I", data, 0x6dc if version == 3 else 0x6d2, start)
    return data+code+bytes(size-len(code)), calls


def check_wide_catch(exe, path):
    for version in (3, 4):
        for mode in ("shared", "mixed", "separate", "over"):
            data, calls = wide_catch(version, mode)
            path.write_bytes(data)
            first, single, again = run(exe, path, ["handlers entry", "handlers 100d", "handlers entry"])
            assert first == again and len(first["lines"]) == 7, first
            value = first["lines"][0]
            assert value == single["lines"][0] and value["rva"] == 0x3000, (first, single)
            s = value["text"]
            if mode == "over":
                assert "budget exhausted" in s and "rethrow" not in s, s
                assert "incomplete handler exits" in first["scope"], first
                continue
            assert "budget exhausted" not in s and s.count("rethrow at") == len(calls), s
            assert ("possible rethrow" in s) == (mode == "mixed"), s
            for pc in calls:
                assert f"rethrow at +{pc:#x}; enclosing try #3" in s, s


def check_descriptors(exe, path):
    for magic in (0x19930520, 0x19930521, 0x19930522):
        for name, expected in ((b"panic_object\0", "panic_object"), (b"rust_panic\0", "rust_panic"),
                               (b"\1\0", "type +0x21d0"), (b"bad\nentry\0", "type +0x21d0"),
                               (b"X"*32, "type +0x21d0")):
            data = cpp_invoice(3)
            struct.pack_into("<I", data, 0x450, magic)
            struct.pack_into("<I", data, 0x48c, 2)
            struct.pack_into("<5I", data, 0x498, 8, 0x21d0, 0, 0x1050, 0)
            struct.pack_into("<5I", data, 0x4ac, 0x40, 0, 0, 0x1080, 0)
            data[0x5e0:0x5e0+len(name)] = name
            path.write_bytes(data)
            answer, = run(exe, path, ["handlers entry"])
            assert [x["rva"] for x in answer["lines"]] == [0x1050, 0x1080], answer
            assert f"catch {expected}" in text(answer) and "catch (...)" in text(answer), answer
    # The executable target is still mandatory, unlike a type's spelling.
    struct.pack_into("<I", data, 0x4b8, 0x1051)
    path.write_bytes(data)
    bad, = run(exe, path, ["handlers entry"])
    assert not bad["lines"] and "unresolved" in bad["scope"], bad


def check_peers(exe, path):
    for fh4 in (False, True):
        data = cpp_invoice(4) if fh4 else invoice(name=None)
        # Two unrelated owners using one private language routine.
        data[0x2e0] = 0xc3
        data[0x2e8:0x2f5] = bytes.fromhex("e8 b3 ff ff ff eb 05 e8 d4 ff ff ff c3")
        struct.pack_into("<I", data, 0x98+140, 36)
        struct.pack_into("<III", data, 0x418, 0x10e8, 0x10f5, 0x21a0)
        if fh4:
            struct.pack_into("<III", data, 0x5a0, 17, 0x10d0, 0x21b0)
            struct.pack_into("<BII", data, 0x5b0, 8, 0x21c0, 0x21d0)
            struct.pack_into("<BBIB", data, 0x5c0, 2, 10, 0x1050, 0x40)
            struct.pack_into("<3B", data, 0x5d0, 2, 0, 2)
        else:
            struct.pack_into("<7I", data, 0x5a0, 9, 0x10d0, 1, 0x10e8, 0x10ef, 1, 0x10ef)
        path.write_bytes(data)
        first, peer, again = run(exe, path, ["handlers 10e8", "handlers entry", "handlers 10e8"])
        assert first == again and "same handler" in first["scope"] and peer["lines"], (first, peer)
        assert "same handler" in peer["scope"], peer
        assert [x["rva"] for x in first["lines"]] == [0x1050 if fh4 else 0x10ef], first
        for offset, replacement in ((0x5a4, 0xe0),  # unrelated handler
                                    (0x49e if fh4 else 0x450, 0x32 if fh4 else 0x0e),  # interior peer PC
                                    (0x5c1 if fh4 else 0x5b8, 0 if fh4 else 0xf0)):  # malformed owner
            damaged = data.copy()
            damaged[offset] = replacement
            path.write_bytes(damaged)
            answer, = run(exe, path, ["handlers 10e8"])
            assert not answer["lines"], (offset, answer)


def check_dense_peers(exe, path):
    # One typed record, thirteen cleanup-only records, then hundreds of
    # independent leaves before a separate, cleanup-only runtime function.
    base = cpp_invoice(4)
    data = bytearray(0x3800)
    data[:0x400] = base[:0x400]
    data[0x800:0xa00] = base[0x400:]
    struct.pack_into("<I", data, 0x98+56, 0x5000)
    struct.pack_into("<IIII", data, 0x98+240+8, 0x600, 0x1000, 0x600, 0x200)
    struct.pack_into("<IIII", data, 0x98+240+40+8, 0x3000, 0x2000, 0x3000, 0x800)
    data[0x2e0] = 0xc3
    rows = [base[0x400:0x418]]
    start = 0x1100
    # The last record will occupy a different page from its witness.
    for i in range(14):
        if i == 13:
            data[0xa00] = 1
            for _ in range(610):
                data[start-0xe00] = 0xc3
                rows.append(struct.pack("<III", start, start+1, 0x2200))
                start += 1
        unwind = 0x2400+32*i
        data[start-0xe00:start-0xe00+8] = bytes.fromhex("90 90 90 90 90 90 90 c3")
        rows.append(struct.pack("<III", start, start+8, unwind))
        struct.pack_into("<III", data, unwind-0x1800, 17, 0x10d0, unwind+12)
        struct.pack_into("<BII", data, unwind-0x1800+12, 8, 0x21c0, 0x21d0)
        start += 8
    struct.pack_into("<BBIB", data, 0x9c0, 2, 10, 0x1050, 0x40)
    struct.pack_into("<3B", data, 0x9d0, 2, 0, 2)
    table = b"".join(rows)
    struct.pack_into("<II", data, 0x98+136, 0x2800, len(table))
    data[0x1000:0x1000+len(table)] = table
    path.write_bytes(data)
    q = f"handlers {start-8:x}"
    a, b, c = run(exe, path, [q, "handlers 1000", q])
    assert a == c and "same handler" in a["scope"] and b["lines"], (a, b)
    assert [row["rva"] for row in a["lines"]] == [0x1050], a
    for offset, value in ((0x848, 0xe0), (0x89e, 0x32)):
        damaged = data.copy()
        damaged[offset] = value
        path.write_bytes(damaged)
        d, = run(exe, path, [q])
        assert not d["lines"], d


def check_seh_page(exe, path):
    # Two separate exception roots end at one CALL. Neither one is
    # a valid single source for its argument values.
    data = invoice()
    data[0x232:0x234] = bytes.fromhex("eb ec")
    path.write_bytes(data)
    exact = "explain call:rva:1020 1"
    a, b, c = run(exe, path, [exact, "explain 1020 1", exact], mode="--session")
    assert text(a) == text(b) == text(c) == "call +0x10b0", (a, b, c)
    assert "shared EH block" in a["scope"] and a["next_skip"] == 1, a
    assert a["lines"][0]["rva"] == 0x1020, a


def check_fh4_counts(exe, path):
    def compressed(n):
        if n < 128:
            return bytes([n << 1])
        return struct.pack("<H", (n << 2) | 1)

    for count in (3, 127, 128, 150, 257):
        data = cpp_invoice(4)
        data.extend(bytes(0x600))
        struct.pack_into("<III", data, 0x98+240+40+8, 0x800, 0x2000, 0x800)
        struct.pack_into("<BIII", data, 0x450, 0x18, 0x2200, 0x2080, 0x20d0)
        # First action unwinds to the count prefix. Walk back from
        # the last state through empty actions to the one destructor.
        prefix = compressed(count)
        first = compressed(len(prefix)*4+3) + struct.pack("<I", 0x1080)
        steps = prefix+first+compressed(len(first)*4)+compressed(4)*(count-2)
        data[0x600:0x600+len(steps)] = steps
        changes = b"\x0a\x00\x00\x1a"+compressed(count)+b"\x0c\x00\x1a\x02\x0c\x00"
        data[0x4d0:0x4d0+len(changes)] = changes
        path.write_bytes(data)
        q = "handlers entry"
        full, first_page, second, repeat = run(exe, path, [q, q+" 1", q+" 1 1", q])
        assert full == repeat and full["lines"] == first_page["lines"]+second["lines"], full
        assert [row["rva"] for row in full["lines"]] == [0x1050, 0x1080], full
        assert "cleanup" in text(second) and "+0x100d" in text(second), second
        # A backward displacement past the count bytes is never valid.
        data[0x600+len(prefix)] = compressed((len(prefix)+1)*4+3)[0]
        path.write_bytes(data)
        bad, = run(exe, path, [q])
        assert not bad["lines"] and "unresolved" in bad["scope"], bad


def check_scoped_delegation(exe, path):
    # The dispatcher passes the address *after* a variable-size scope
    # table to its checker. The saved mask has to come from that address.
    for local in (False, True):
        data = delegate(invoice())
        struct.pack_into("<I", data, 0x408, 0x2040)
        struct.pack_into("<I", data, 0x448, 0x1100)
        code = bytearray.fromhex(
            "53 55 56 57 41 56 48 83 ec 20 4d 8b 51 38 48 89 d6 4d 89 c6 "
            "48 89 cd 4c 89 ca 48 89 f1 4c 89 cf 41 8b 1a 48 c1 e3 04 49 03 da 4c 8d 43 04")
        code += direct(0xe8, 0x1100+len(code), 0x10c0)
        code += bytes.fromhex("b8 01 00 00 00 85 43 04 74 11 49 89 f9 4d 89 f0 48 89 f2 48 89 e9")
        code += direct(0xe8, 0x1100+len(code), 0x10e0)
        code += bytes.fromhex("48 83 c4 20 41 5e 5f 5e 5d 5b c3")
        data[0x300:0x300+len(code)] = code
        struct.pack_into("<I", data, 0x41c, 0x1100+len(code))
        if local:
            # Only this other owner uses the private delegate directly.
            data[0x2e0] = 0xc3
            data[0x2e8:0x2f5] = bytes.fromhex("e8 b3 ff ff ff eb 05 e8 d4 ff ff ff c3")
            struct.pack_into("<I", data, 0x98+140, 48)
            data[0x424:0x430] = data[0x418:0x424]
            struct.pack_into("<III", data, 0x418, 0x10e8, 0x10f5, 0x21a0)
            struct.pack_into("<7I", data, 0x5a0, 9, 0x10e0, 1, 0x10e8, 0x10ef, 0x1080, 0x10ef)

        def enabled(mask, stride=4):
            data[0x470] = mask
            data[0x300+code.index(bytes.fromhex("48 c1 e3 04"))+3] = stride
            path.write_bytes(data)
            row, = run(exe, path, ["handlers entry"])
            return "same handler" in row["scope"] or "GSHandlerCheck_SEH" in row["scope"]

        assert enabled(1) and not enabled(2) and not enabled(0)
        assert not enabled(1, 3)


def check_independent_catches(exe, path):
    data = cpp_invoice(4)
    data[0x2e0] = 0xc3
    data[0x2e8:0x2f5] = bytes.fromhex("e8 b3 ff ff ff eb 05 e8 d4 ff ff ff c3")
    struct.pack_into("<I", data, 0x98+140, 36)
    struct.pack_into("<III", data, 0x418, 0x10e8, 0x10f5, 0x21a0)
    # Entry supplies an independently typed record. A second owner
    # has an active catch without a continuation slot.
    struct.pack_into("<III", data, 0x5a0, 25, 0x10d0, 0x21b0)
    struct.pack_into("<BII", data, 0x5b0, 0x10, 0x21d0, 0x21e0)
    struct.pack_into("<4BI", data, 0x5d0, 2, 0, 0, 2, 0x21f0)
    struct.pack_into("<BBI", data, 0x5f0, 2, 0, 0x1050)
    struct.pack_into("<3B", data, 0x5e0, 2, 0, 2)
    # This catch owns a different state map and destructor, both
    # relative to the catch funclet, not its parent.
    data[0x4c0] = 17
    struct.pack_into("<II", data, 0x4c8, 0x10d0, 0x20e0)
    struct.pack_into("<BIIB", data, 0x4e0, 9, 0x21c0, 0x20f0, 0)
    struct.pack_into("<3B", data, 0x4f0, 2, 2*13, 2)
    struct.pack_into("<BBIB", data, 0x5c0, 2, 10, 0x1080, 0x40)
    path.write_bytes(data)
    q = "handlers 10e8"
    parent, child, again = run(exe, path, [q, "handlers 1050", q])
    assert parent == again and [r["rva"] for r in parent["lines"]] == [0x1050, 0x1080], parent
    assert parent["lines"][0]["text"].startswith("catch ") and "continues" not in text(parent), parent
    assert "nested cleanup object" in parent["lines"][1]["text"] and "in catch +0x1050" in text(parent), parent
    assert [r["rva"] for r in child["lines"]] == [0x1080] and "[+0x105d," in text(child), child
    # A broken child must not invalidate its independently verified
    # parent. Conversely the two weaker records cannot certify each other.
    for offset in (0x5c1, 0x49e):
        damaged = data.copy()
        damaged[offset] = 0 if offset == 0x5c1 else 0x32
        path.write_bytes(damaged)
        outer, inner = run(exe, path, [q, "handlers 1050"])
        assert bool(outer["lines"]) == (offset == 0x5c1), outer
        assert not inner["lines"] and "nested" not in text(outer), (outer, inner)


def check_exits(exe, path):
    for indirect in (False, True):
        for setup, stop in (("ba 01 00 00 00", True), ("83 ca 01", True),
                            ("ba 02 00 00 00 b9 63 73 6d e0", False),
                            ("85 c9 74 05 ba 01 00 00 00", False),
                            ("ba 01 00 00 00 85 c9 75 02 31 d2", False),
                            ("ba 01 00 00 00 e8 00 00 00 00", False),
                            ("85 c9 74 01 c3 ba 01 00 00 00", False),
                            ("85 c9 74 01 90 ba 01 00 00 00 b9 63 73 6d e0", True)):
            code = bytes.fromhex("48 83 ec 28 "+setup)
            site = 0x1040+len(code)
            code += b"\xff\x15"+struct.pack("<i", 0x2080-site-6) if indirect else branch(0xe8, site, 0x10d0)
            code += bytes.fromhex("48 83 c4 28 c3")
            path.write_bytes(fixture(code, name="RaiseException", dll="KERNEL32.dll"))
            calls, raw, refs, repeat = run(exe, path, ["calls entry", "asm func:entry",
                                                       "xref 10e0", "calls entry"])
            assert calls == repeat and len(calls["lines"]) == (1 if stop else 2), (setup, calls)
            assert ("noreturn" in text(raw)) == stop, (setup, raw)
            assert any(x["rva"] == 0x1005 for x in refs["lines"]) != stop, (setup, refs)
        for provider, symbol, stop in (("kernel32.dll", "RaiseException", True),
                                        ("apps.dll", "RaiseException", False),
                                        ("vcruntime140_1.dll", "_CxxThrowException", True),
                                        ("msvcrt.dll", "longjmp", True),
                                        ("private.dll", "longjmp", False),
                                        ("vcruntime140.dll", "__intrinsic_setjmp", False)):
            path.write_bytes(fixture(code, name=symbol, dll=provider))
            raw, = run(exe, path, ["asm func:entry"])
            assert ("noreturn" in text(raw)) == stop, (provider, symbol, raw)


def mingw_split():
    data = gnu_invoice()
    data[0x200:0x241] = bytes.fromhex("53 4883ec30 85c9 7447 85d2 7553 4883c430 5b c3").ljust(65, b"\xcc")
    data[0x440:0x450] = bytes.fromhex("19050200 05520130 d0100000 ffff0100")
    struct.pack_into("<I", data, 0x410, 0x107b)
    for ip, destination in ((0x1050, 0x10a0), (0x1060, 0x10a0), (0x1070, 0x10b0)):
        start = ip-0xe00
        data[start:start+11] = branch(0xe8, ip, destination)+bytes.fromhex("4883c430 5b c3")
    # MinGW's synthetic frame contains a SAVE_NONVOL at the inherited
    # offset and the combined frame size, both at code offset zero.
    data[0x4c0:0x4dc] = bytes.fromhex("19000300 00340600 00620000 d0100000 ffff0108 00052000 10052000")
    return data


def check_split(exe, path):
    data = mingw_split()
    path.write_bytes(data)
    # A reusable physical listing may contain a direct branch only to
    # a later cold piece. Link its target even before the first cold PC.
    def check_replay():
        for cmd in ("explain detail=full 1000 60", "explain 1000 60"):
            baseline, = run(exe, path, [cmd])
            _, after, _, again = run(exe, path, ["calls 1000", cmd, "asm func:1000 60", cmd])
            assert baseline == after == again, (cmd, baseline, after, again)

    check_replay()
    commands = ["handlers 1000", "calls 1000", "calls 1050", "handlers 1050",
                "calls direct:1050 3", "calls direct:1000 1 1", "handlers 1000", "calls 1000"]
    hot, first, second, cold, direct, page, again, replay = run(exe, path, commands)
    assert not hot["lines"] and hot == again and len(cold["lines"]) == 2, (hot, cold, again)
    assert first == replay and first["lines"] == second["lines"], (first, second, replay)
    assert "+0x10a0 x2" in text(first) and "+0x10b0 ; EH" in text(first), first
    assert "function +0x1000" in second["scope"] and "partial" not in first["scope"], (first, second)
    assert [row["rva"] for row in direct["lines"]] == [0x1050, 0x1060, 0x1070], direct
    assert page["lines"] == direct["lines"][1:2], page
    for index, value in ((0x4c6, 5), (0x4cc, 0xb0), (0x4d2, 0), (0x44e, 0), (0x205, 0xc3)):
        trial = data.copy()
        trial[index] = value
        path.write_bytes(trial)
        if index == 0x4c6:  # mismatched inherited SAVE_NONVOL
            check_replay()
        hot, cold = run(exe, path, ["calls 1000", "calls 1050"])
        assert not hot["lines"] and "function +0x1000" not in cold["scope"], (index, hot, cold)


def nested_cold(saved, *, broken=""):
    data = gnu_invoice()
    data[0x200:0x2a0] = b"\xcc"*0xa0
    prologue = bytes.fromhex("53 48 83 ec 30" if saved else "48 83 ec 38")
    restore = bytes.fromhex("48 83 c4 30 5b c3" if saved else "48 83 c4 38 c3")
    pc = 0x1000+len(prologue)
    text_hot = prologue + direct(0xe8, pc, 0x10a0) + restore
    data[0x200:0x200+len(text_hot)] = text_hot
    data[0x220:0x225] = direct(0xe9, 0x1020, 0x1050)
    header = bytes.fromhex("19050200 05520130" if saved else "19040100 04620000")
    data[0x440:0x454] = header+bytes.fromhex("d0100000 ffff0104")+bytes([len(prologue), 5, 32, 0])
    struct.pack_into("<I", data, 0x410, 0x109c)
    # Four direct sites on a chain of throws, and an unrelated cold
    # entry that is never reached (neither directly nor through a pad).
    for at in range(0x1050, 0x1091, 16):
        block = direct(0xe8, at, 0x10b0) + restore
        data[at-0xe00:at-0xe00+len(block)] = block
    data[0x28c] = 0xc3
    inherited = bytes.fromhex("19000300 00340600 00620000" if saved else "19000100 00620000")
    extra = inherited + bytes.fromhex("d0100000 ffff0110 00051000 10052000 20053000 40053c00")
    data[0x4c0:0x4c0+len(extra)] = extra
    if broken == "depth":
        data[0x4c5+(4 if saved else 0)] = 0x52
    elif broken == "branch":
        data[0x220] = 0xc3
    elif broken == "empty":
        data[0x200+len(prologue):0x205+len(prologue)] = b"\x90"*5
    elif broken == "short":
        data[0x4c0+len(inherited)+13] = 4
    return data, pc


def check_nested_cold(exe, path):
    for saved in (False, True):
        for fault in ("", "depth", "branch", "empty", "short"):
            data, pc = nested_cold(saved, broken=fault)
            path.write_bytes(data)
            a, b, c, raw, page, repeat = run(exe, path, [
                "calls direct:entry 128", "handlers entry", "handlers 1050", "asm func:entry 50",
                "calls direct:entry 2 2", "calls direct:entry 128"])
            expect = [pc]
            if not fault:
                expect += [0x1050, 0x1060, 0x1070, 0x1080]
            elif fault == "short":
                expect += [0x1050, 0x1060]
            elif fault == "empty":
                expect = []
            assert ("partial: nested EH" in a["scope"]) == (fault == "short"), a
            assert a == repeat and [x["rva"] for x in a["lines"]] == expect, (saved, fault, a)
            assert page["lines"] == a["lines"][2:4], (page, a)
            assert all(" EH" in x["text"] for x in a["lines"][1:]), a
            assert not any(0x1050 <= x["rva"] < 0x109c for x in raw["lines"]), raw
            assert len(b["lines"]) == 1 and len(c["lines"]) == 4, (b, c)
            if fault in ("", "short"):
                commands = ["calls direct:entry 128", "explain @call:3 1", "explain detail=full @call:3 1",
                            "handlers @call:3 1", "asm @call:3 1"]
                raw_lines = subprocess.check_output([exe, path, "--session", "--json=v2"],
                                                    input=("\n".join(commands)+"\n").encode()).splitlines()
                result, *pages = map(json.loads, raw_lines)
                assert (result["coverage"]["status"] == "partial") == bool(fault), result
                assert len(pages) == 4 and all(x["lines"][0]["at"] == "0x1060" for x in pages), pages
                assert "landing pad" in text(pages[2]), pages[2]


def chain_cold(n, loop=False, stretch=False):
    # Each protected CALL transfers to a different pad. A loop into a
    # previously visited landing must neither repeat nor exhaust the walk.
    def leb(v):
        return bytes([128 | (v & 127)])+leb(v >> 7) if v >= 128 else bytes([v])

    data, pc = nested_cold(False)
    start = 0x5000
    assert 2 <= n <= 1800
    stride = 32 if stretch else 16
    size = (n*stride+0x1ff) & ~0x1ff
    data.extend(bytes(0x3400+size-len(data)))
    struct.pack_into("<H", data, 0x86, 3)
    struct.pack_into("<I", data, 0x98+56, (start+size+0xfff) & ~0xfff)
    struct.pack_into("<III", data, 0x98+240+40+8, 0x3000, 0x2000, 0x3000)
    struct.pack_into("<8s4I12xI", data, 0x98+240+80, b".cold", size, start, size, 0x3400, 0x60000020)
    struct.pack_into("<3I", data, 0x40c, start, start+stride*n, 0x2400)
    data[0x220:0x225] = direct(0xe9, 0x1020, start)
    actions = bytearray()
    for i in range(n):
        pos = stride*i
        block = direct(0xe8, start+pos, 0x10b0) + b"\x90"*(stride-16) + bytes.fromhex("4883c438 c3")
        data[0x3400+pos:0x3400+pos+len(block)] = block
        if i+1 < n or loop:
            actions += leb(pos)+leb(5)+leb(pos+stride if i+1 < n else stride)+leb(0)
    table = bytes.fromhex("19000100 00620000 d0100000 ffff01")+leb(len(actions))+actions
    data[0x800:0x800+len(table)] = table
    return data, [pc] + list(range(start, start+stride*n, stride))


def check_long_chain(exe, path):
    for n, loop in ((273, False), (341, True), (1510, False)):
        data, expect = chain_cold(n, loop)
        path.write_bytes(data)
        a, b, later = run(exe, path, ["calls direct:entry 2000", "calls direct:5000 2000",
                                      "calls direct:entry 10 251"])
        assert [x["rva"] for x in a["lines"]] == expect, (a["scope"], len(a["lines"]))
        assert "partial" not in a["scope"] and a["lines"] == b["lines"], (a["scope"], b["scope"])
        assert later["lines"] == a["lines"][251:261], later
    data, _ = chain_cold(1510, stretch=True)
    path.write_bytes(data)
    a, = run(exe, path, ["calls direct:entry 2000"])
    assert "partial: nested EH" in a["scope"] and 500 < len(a["lines"]) < 1511, a["scope"]


def check_cleanup_calls(exe, path):
    def cleanup(setup, target, unwind, offset=0):
        data = gnu_invoice()
        data[0x250:0x250+len(target)] = target
        struct.pack_into("<I", data, 0x410, 0x1050+len(target))
        data[0x44c:0x454] = bytes([255, 255, 1, 4, 13, 5, 24+offset, 0])
        data[0x4c0:0x4c0+len(unwind)] = unwind
        pad = bytes.fromhex(setup)
        pc = 0x1018+len(pad)
        pad += direct(0xe8, pc, 0x1050)
        pad += b"\xff\x15"+struct.pack("<i", 0x22c0-0x1018-len(pad)-6)
        data[0x218:0x218+len(pad)] = pad
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        row, full, repeat = run(exe, path, [query, "explain entry 32", query], mode="--session")
        assert text(row).startswith("EH ") and text(row) == text(repeat), (row, repeat)
        assert ("EH sub_1050(" in text(row)) == ("EH sub_1050(" in text(full)), (row, full)
        return "EH sub_1050(" in text(row)

    # A local store at +40 is inside the 48-byte unwind allocation.
    # +32 may prepare slot five, +48 would clobber the prologue save.
    for setup, valid in (("48895c2428 4889d9", True), ("48895c2420 4889d9", False),
                         ("48895c2430 4889d9", False), ("48895c2428 31d2 4889d9", False)):
        assert cleanup(setup, bytes.fromhex("488b01 c3"), bytes.fromhex("01000000")) == valid, setup

    # The recursive helper forwards the original RCX unchanged and
    # dereferences RDX. Both positions need real local assignments
    # after every landing point. A path skipping RCX is insufficient.
    unwind = bytes.fromhex("01 06 03 00 06 42 02 30 01 60 00 00")
    target = bytes.fromhex("56 53 4883ec28 4889ce 4889d3 4885d2 7422 488b5320 4889f1")
    target += direct(0xe8, 0x1050+len(target), 0x1050)
    target += bytes.fromhex("4889d9 488b5b08 ba18000000")
    target += direct(0xe8, 0x1050+len(target), 0x10b0)+bytes.fromhex("4885db 75de 4883c428 5b 5e c3")
    setup = "4889d9 488b542428"
    assert cleanup(setup, target, unwind)
    assert not cleanup(setup, target, unwind, 3)
    for bad in ("4889d9", "488b542428", "7403 "+setup, setup+" 4531c0"):
        assert not cleanup(bad, target, unwind), bad


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(sys.argv[1]).resolve()
        path = Path(folder)/"exception.dll"
        check_descriptors(exe, path)
        check_peers(exe, path)
        check_dense_peers(exe, path)
        check_wide_catch(exe, path)
        check_state_tree(exe, path)
        check_seh_page(exe, path)
        check_fh4_counts(exe, path)
        check_scoped_delegation(exe, path)
        check_independent_catches(exe, path)
        check_exits(exe, path)
        check_split(exe, path)
        check_nested_cold(exe, path)
        check_long_chain(exe, path)
        check_cleanup_calls(exe, path)
    print("[PASS] independent EH records and site-specific noncontinuable raises")
