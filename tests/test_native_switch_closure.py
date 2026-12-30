"""Read-only PE fixtures for shared x64 dispatch and back edges."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image, program


def fixture():
    data = image()
    data[0x200:0x300] = b"\xcc" * 256
    data[0x27f] = 0xc3
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 12)
    struct.pack_into("<III", data, 0x4e0, 0x1000, 0x1080, 0)
    return data


def emit(data, at, code):
    raw = bytes.fromhex(code)
    data[0x200 + at:0x200 + at + len(raw)] = raw


def copied_selector(exe, root):
    # The compare and the actual table index are different registers.
    # Neither the copy nor the base definition is in the dispatch block.
    def sample(copy="41 89 ca", alternate="eb 0e"):
        data = fixture()
        emit(data, 0, "85 d2 74 0c 4c 8d 05 f5 0f 00 00 " + copy + " eb 10")
        emit(data, 0x10, alternate)
        emit(data, 0x20, "83 f9 02 77 3b 4b 63 04 90 4c 01 c0 ff e0")
        for n, at in enumerate((0x40, 0x48, 0x50, 0x60), 1):
            emit(data, at, f"b8 {n:02x} 00 00 00 c3")
        struct.pack_into("<iii", data, 0x400, 0x1040-0x2000, 0x1048-0x2000, 0x1050-0x2000)
        return data

    def inspect(data, state):
        path = root / "copies.exe"
        path.write_bytes(data)
        cmd = b"explain entry 64\nasm func:entry 64\nxref 1050\nexplain 102c[*] 8\nguards 1050\n"
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmd,
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        brief, listing, refs, cases, guards = map(json.loads, raw.splitlines())
        assert ("case r10@+0x1025 [2]" in str(guards)) == (state == "full"), (state, guards)
        text = str(brief["lines"])
        assert ("switch (r10 at +0x1025)" in text) == (state == "full"), brief
        assert ("possible targets (r10 at +0x1025)" in text) == (state == "path"), brief
        assert "default:" not in text, brief
        assert ("partial" in listing["scope"]) == (state != "full"), listing
        arms = {0x1040, 0x1048, 0x1050}
        reached = arms & {row["rva"] for row in listing["lines"]}
        assert reached == (set() if state == "none" else arms), listing
        assert [row["rva"] for row in refs["lines"]] == ([0x102c] if state == "full" else []), refs
        if state != "none":
            assert [line["rva"] for line in cases["lines"]] == sorted(arms), cases
            assert ("possible" in cases["scope"]) == (state == "path"), cases

    both = sample(alternate="4c 8d 05 e9 0f 00 00 41 89 ca eb 04")
    inspect(both, "full")
    # No base on one path. Swapping branch order cannot turn the
    # surviving evidence into a definitive xref or a default case.
    inspect(sample(), "path")
    swapped = both.copy()
    emit(swapped, 4, "eb 1a")
    inspect(swapped, "path")
    for copy in ("49 89 ca", "41 89 d2"):  # uncleared high half, unrelated register
        inspect(sample(copy), "none")
    for at, change in ((0x48, "41 89 d2 eb d3"), (0x48, "45 31 c0 eb d3"),  # back edges
                       (0x13, "09 10 00 00"), (0x17, "41 89 d2")):  # different base or selector
        damaged = both.copy()
        emit(damaged, at, change)
        inspect(damaged, "none")
    invalid = sample()
    struct.pack_into("<i", invalid, 0x404, 0)  # destination in the slot array
    inspect(invalid, "none")


def narrow_copies(exe, root):
    # MOVZX runs in an earlier block. The guard checks CX or CL.
    # A back edge can lose that relation if R10 is already bounded.
    path = root / "narrow-copies.exe"
    for source, compare, branch, arm, valid in (
            ("44 0f b7 d1", "66 83 f9", "", "c3", True),
            ("44 0f b6 d1", "80 f9", "", "c3", True),
            ("4c 0f b7 d1", "66 83 f9", "", "eb de", True),
            ("44 0f b7 d1", "80 f9", "", "c3", False),
            ("44 0f b6 d1", "80 fd", "", "c3", False),
            ("44 0f b7 d2", "66 83 f9", "", "c3", False),
            ("44 0f b7 d1", "66 83 f9", "b1 01", "c3", False),
            ("44 0f b7 d1", "66 83 f9", "41 b2 08", "c3", False),
            ("44 0f b7 d1", "66 83 f9", "", "66 89 d1 eb db", True),
            ("44 0f b7 d1", "66 83 f9", "", "41 ba 01000000 eb d8", True),
            ("44 0f b7 d1", "66 83 f9", "", "41 ba 03000000 eb d8", False),
            ("44 0f b7 d1", "66 83 f9", "", "41 ba 00000100 eb d8", False),
            ("44 0f b7 d1", "66 83 f9", "", "41 b2 08 eb db", False),
            ("44 0f b7 d1", "66 83 f9", "45 85 d2 74 50", "c3", False)):
        data = fixture()
        setup = source + " 4c 8d 05 f5 0f 00 00 " + branch
        emit(data, 0, setup + f" eb {0x1e-len(bytes.fromhex(setup)):02x}")
        guard = bytes.fromhex(compare + " 02 77")
        after = 0x21 + len(guard)
        jump = 0x1007 + after
        emit(data, 0x20, guard.hex() + f" {0x60-after:02x} 4b 63 04 90 4c 01 c0 ff e0")
        emit(data, 0x40, arm)
        for at in (0x48, 0x50, 0x60):
            emit(data, at, "b8 01000000 c3")
        struct.pack_into("<iii", data, 0x400, 0x1040-0x2000, 0x1048-0x2000, 0x1050-0x2000)
        path.write_bytes(data)
        commands = f"asm func:entry 64\nxref 1050\nexplain {jump:x}[*] 8\nexplain entry 64\n"
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(),
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        listing, refs, table, body = map(json.loads, result.splitlines())
        assert ("partial" not in listing["scope"]) == valid, listing
        assert ("switch (" in str(body["lines"])) == valid, body
        assert (table.get("scope") == "switch; 3 slots") == valid, table
        hits = [r["rva"] for r in refs["lines"] if r["text"] == "indirect-jump"]
        assert hits == ([jump] if valid else []), refs
        if valid:
            assert [r["rva"] for r in table["lines"]] == [0x1040, 0x1048, 0x1050], table
            assert "default:" not in str(body["lines"]), body


def guarded_nonzero_selector(exe, root):
    # The outer JBE narrows R10 itself. A later word comparison reads
    # a copy. Slot zero and the first admissible index share its target.
    path = root / "nonzero-selector.exe"
    for memory in (False, True):
        for wide, zero, one, default, arm, valid in (
                ("49 83 fa 03", 0x40, 0x40, 0x40, "c3", True),
                ("49 83 fa 03", 0x58, 0x40, 0x40, "c3", False),
                ("49 83 fa 03", 0x40, 0x48, 0x40, "c3", False),
                ("49 83 fa 03", 0x40, 0x40, 0x48, "c3", False),
                ("49 83 fb 03", 0x40, 0x40, 0x40, "c3", False),
                ("49 83 fa 03", 0x40, 0x40, 0x40, "41 ba 04 00 00 00 eb d8", False)):
            data = fixture()
            emit(data, 0, "44 0f b7 d1")
            emit(data, 4, "66 44 89 54 24 20 eb 04" if memory else "44 89 d2 eb 07")
            emit(data, 0x10, "45 85 d2 74 4b " + wide + " 76 05 c3")
            guard = "66 83 7c 24 20 03" if memory else "66 83 fa 03"
            after = 0x22 + len(bytes.fromhex(guard))
            emit(data, 0x20, guard + f" 77 {default-after:02x} 4c 8d 05")
            struct.pack_into("<i", data, 0x203 + after, 0x1000 - after - 7)
            emit(data, after + 7, "4b 63 04 90 4c 01 c0 ff e0")
            jump = 0x1000 + after + 14
            emit(data, 0x40, arm)
            for at in (0x48, 0x50, 0x58, 0x60):
                emit(data, at, "c3")
            struct.pack_into("<4i", data, 0x400, zero-0x1000, one-0x1000, 0x48-0x1000, 0x50-0x1000)
            path.write_bytes(data)
            cmds = f"asm func:entry 1\nexplain {jump:x}[*] 4\nxref 1050\nxref 1058\nexplain entry 64\n"
            raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmds.encode(),
                env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
            listing, cases, refs, absent, body = map(json.loads, raw.splitlines())
            assert (cases.get("scope") == "switch; 4 slots") == valid, cases
            assert not any(r["rva"] == jump for r in absent["lines"]), absent
            if valid:
                assert "partial" not in listing["scope"], listing
                assert [r["rva"] for r in refs["lines"] if r["text"] == "indirect-jump"] == [jump], refs
                assert [r["rva"] for r in cases["lines"]] == [0x1040, 0x1040, 0x1048, 0x1050], cases
                assert "default:" not in str(body["lines"]), body


def frame_guarded_selector(exe, root):
    # A prior guard bounds the whole register. The final stack compare
    # does not prove that bound and cannot supply a default edge.
    path = root / "frame-guard.exe"
    for prior, before, first, arm, valid in (
            ("49 83 fa 03", "90", 0x40, "c3", True),
            ("49 83 fa 03", "89 54 24 20", 0x40, "c3", True),
            ("49 83 fa 03", "90", 0x58, "c3", False),
            ("49 83 fb 03", "90", 0x40, "c3", False),
            ("49 83 fa 04", "90", 0x40, "c3", False),
            ("49 83 fa 03", "41 b2 04", 0x40, "c3", False),
            ("49 83 fa 03", "90", 0x40, "41 ba 04 00 00 00 eb d8", False)):
        data = fixture()
        emit(data, 0, "41 89 ca 44 89 54 24 20 " + prior + " 76 12 c3")
        emit(data, 0x20, "90 90 90 90 83 7c 24 20 03 77 15 4c 8d 05 ce 0f 00 00 "
                         "4b 63 04 90 4c 01 c0 ff e0")
        emit(data, 0x20, before)
        emit(data, 0x40, arm)
        for at in (0x48, 0x50, 0x58, 0x60):
            emit(data, at, "c3")
        struct.pack_into("<4i", data, 0x400, first-0x1000, 0x48-0x1000, 0x50-0x1000, 0x60-0x1000)
        path.write_bytes(data)
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 1\nexplain 1039[*] 4\nxref 1060\nexplain entry 64\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        listing, cases, refs, body = map(json.loads, raw.splitlines())
        assert (cases.get("scope") == "switch; 4 slots") == valid, cases
        if valid:
            assert "partial" not in listing["scope"], listing
            assert [r["rva"] for r in cases["lines"]] == [0x1040, 0x1048, 0x1050, 0x1060], cases
            assert [r["rva"] for r in refs["lines"] if r["text"] == "indirect-jump"] == [0x1039], refs
            assert "default:" not in str(body["lines"]), body
        elif prior != "49 83 fa 03" or before == "41 b2 04":
            assert not any(r["rva"] == 0x1039 for r in refs["lines"]), refs


def saved_selector(helper="test", spill="", change=""):
    data = fixture()
    struct.pack_into("<II", data, 0x98 + 136, 0x20d0, 36)
    for n, (a, b) in enumerate(((0, 0x80), (0x80, 0xe0), (0xe0, 0xf0))):
        struct.pack_into("<III", data, 0x4d0 + 12*n, 0x1000+a, 0x1000+b, 0)
    # Compare EBX but address with R10; both are copies of the same input.
    emit(data, 0, "48 83 ec 38 41 89 ca 89 cb 4c 8d 3d f0 0f 00 00 "
         "e8 6b 00 00 00 83 fb 02 77 46 4b 63 04 97 4c 01 f8 ff e0")
    for at in (0x30, 0x40, 0x50, 0x60):
        emit(data, at, f"b8 {at:02x} 00 00 00 48 83 c4 38 c3")
    struct.pack_into("<iii", data, 0x400, *(at-0x2000 for at in (0x1030, 0x103a if spill else 0x1040, 0x1050)))
    if spill:
        raw = "4c 89 54 24 28 45 31 d2 " + spill + " 4c 8b 54 24 28"
        emit(data, 0x3a, raw + f" eb {0x110-0x3c-len(bytes.fromhex(raw)):02x}")
    if helper == "test":
        emit(data, 0x80, "4d 0f a3 c1 72 01 c3 " + (change or "c3"))
    else:
        # Helper with both a nested leaf and an independent jump table.
        emit(data, 0x80, "48 83 ec 28 e8 57 00 00 00 83 fa 01 77 22 "
             "4c 8d 05 8b 0f 00 00 89 d0 49 63 04 80 4c 01 c0 ff e0")
        emit(data, 0xb0, "48 83 c4 28 c3")
        emit(data, 0xc0, (change if helper == "table" else "") + " 48 83 c4 28 c3")
        emit(data, 0xe0, (change if helper == "child" else "") + " c3")
        struct.pack_into("<ii", data, 0x420, 0x10b0-0x2020, 0x10c0-0x2020)
    return data


def masked_slots(change=""):
    data = fixture()
    # Mask permits 16 values. Only 10 slot addresses have DIR64 evidence.
    emit(data, 0, "4c 8d 25 f9 0f 00 00 89 c8 83 e0 0f 41 ff 24 c4")
    emit(data, 0x20, "89 d0 83 e0 0f 49 8b 04 c4 ff e0")
    for n in range(9):
        emit(data, 0x30+8*n, f"b8 {n:02x} 00 00 00 c3")
    targets = [0x1020]+[0x1030+8*n for n in range(9)]
    fixups = [0xa000+8*i for i in range(10)]
    struct.pack_into("<10Q", data, 0x400, *(0x140000000+x for x in targets))
    if change == "missing":
        fixups[3] = 0
    elif change == "duplicate":
        fixups += [fixups[1], 0]
    elif change == "continued":
        fixups += [0xa050, 0]
    elif change == "gap":
        struct.pack_into("<Q", data, 0x400+8*5, 0)
    elif change == "later":
        struct.pack_into("<Q", data, 0x400+8*12, 0x140001050)
        fixups += [0xa060, 0]
    elif change == "other":
        struct.pack_into("<Q", data, 0x400+8*7, 0x140001090)
        emit(data, 0x90, "c3")
    elif change == "writable":
        struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
    elif change == "clobber":
        emit(data, 0x20, "45 31 e4 89 d0 83 e0 0f 49 8b 04 c4 ff e0")
    size = 8+2*len(fixups)
    struct.pack_into("<II", data, 0x98+152, 0x20a0, size)
    struct.pack_into("<II", data, 0x4a0, 0x2000, size)
    struct.pack_into(f"<{len(fixups)}H", data, 0x4a8, *fixups)
    return data


def selector_calls(exe, root):
    path = root / "helper.exe"
    for args, expected in (
            ({}, "full"), ({"helper": "table"}, "full"),
            ({"change": "45 31 d2 c3"}, "none"),
            ({"helper": "table", "change": "45 31 d2"}, "none"),
            ({"helper": "table", "change": "eb d3"}, "none"),  # bypass the nested guard
            ({"helper": "child", "change": "41 b2 00"}, "none"),
            ({"helper": "child", "change": "ff d0"}, "none"),
            ({"spill": "90"}, "full"),
            ({"spill": "89 01"}, "path"),  # unknown alias
            ({"spill": "89 4c 24 28"}, "none"),  # definite overlap
            ({"spill": "31 db"}, "none")):       # guard copy no longer live
        path.write_bytes(saved_selector(**args))
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"xref 1050 8\nasm func:entry 64\nexplain entry 64\nexplain 1021[*] 8\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, listing, text, rows = map(json.loads, raw.splitlines())
        assert [r["rva"] for r in refs["lines"]] == ([0x1021] if expected == "full" else []), (args, refs)
        assert ("partial" in listing["scope"]) == (expected != "full"), (args, listing)
        assert any(r["rva"] == 0x1050 for r in listing["lines"]) == (expected != "none"), (args, listing)
        assert ("switch (" in str(text["lines"])) == (expected == "full"), (args, text)
        assert ("possible targets" in str(text["lines"])) == (expected == "path"), (args, text)
        # An explicit mapping request can independently inspect the
        # physical slots even when the switch failed the path proof.
        if expected == "none":
            assert "error" in rows or "assumes table base" in rows["scope"], (args, rows)
        else:
            assert len(rows["lines"]) == 3 and ("possible" in rows["scope"]) == (expected == "path"), (args, rows)


def pointer_prefixes(exe, root):
    path = root / "masked.exe"
    for change in ("", "clobber", "missing", "duplicate", "continued", "gap", "other", "writable", "later"):
        path.write_bytes(masked_slots(change))
        raw = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"explain entry 64\nexplain detail=full entry 64\nexplain 100c[*] 16\nexplain 1029[*] 16\n"
                  b"explain 100c[10] 1\nexplain entry 64\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        brief, full, first, second, unused, again = map(json.loads, raw.splitlines())
        visible = change in ("", "clobber")
        assert len(first.get("lines", ())) == (10 if visible else 0), (change, first)
        assert len(second.get("lines", ())) == (0 if change else 10), (change, second)
        assert "error" in unused, (change, unused)
        if not visible:
            continue
        assert "selector range unproven" in first.get("scope", ""), first
        assert "switch (" not in str(brief["lines"]), brief
        if not change:
            assert first["lines"] == second["lines"], (first, second)
            assert str(brief["lines"]).count("0:+0x1020") == 1, brief
            assert "at +0x1029 = +0x100c[*]" in str(brief["lines"]), brief
            assert str(full["lines"]).count("0:+0x1020") == 2, full
            assert brief["lines"] == again["lines"], again


def local_case_calls(exe, root):
    # The first table has real code labels even if its selector has
    # unproved high values. Index the E8 inside the case, not a new
    # unconditional jump into it. Corrupt relocation runs supply neither.
    path = root / "local-cases.exe"

    def inspect(data, expected, dispatch):
        emit(data, 0x50, "e8 5b000000 c3")
        emit(data, 0xb0, "8b c1 c3")
        path.write_bytes(data)
        output = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"xref call:10b0\nxref 1050\nexplain call:1050 1\nxref call:10b0\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, edges, call, again = map(json.loads, output.splitlines())
        assert refs["lines"] == again["lines"] and refs["coverage"] == "partial", refs
        assert [r["rva"] for r in refs["lines"]] == ([0x1050] if expected else []), refs
        assert not [r for r in edges["lines"] if r["rva"] == dispatch], edges
        assert ("error" not in call) == expected, call

    for flaw in ("", "missing", "duplicate", "continued", "gap", "other", "writable", "later"):
        data = masked_slots(flaw)
        # Keep the hoisted base beyond the independent short backwards
        # register walk. Do not overwrite the first case while doing so.
        struct.pack_into("<Q", data, 0x400, 0x140001078)
        emit(data, 7, "90 "*32 + "89 c8 83 e0 0f 41 ff 24 c4")
        emit(data, 0x78, "c3")
        inspect(data, not flaw, 0x102c)
    for first in (0x1078, 0x1001):
        # The immediate bytes at +1 decode as XOR EAX,EAX by themselves.
        # They belong to MOV, so the entire run is unsuitable for seeding.
        data = masked_slots()
        emit(data, 0, "b8 31 c0 90 90 4c 8d 25 f4 0f 00 00" + " 90"*32 +
             " 89 c8 83 e0 0f 41 ff 24 c4")
        struct.pack_into("<QQ", data, 0x400, 0x140001078, 0x140000000 + first)
        emit(data, 0x78, "c3")
        inspect(data, first == 0x1078, 0x1031)
    # On a back edge the saved selector can have an unknown alias. A
    # definite overlap invalidates the table even for the local listing.
    for write in ("89 01", "89 4c 24 28"):
        inspect(saved_selector(spill=write), write == "89 01", 0x1021)


def retry_default(exe, root):
    # Hoist the table, test an outer exit, then retry that exit on JA.
    # The selector load can use memory or a zero-extended register.
    path = root / "retry.exe"
    for guard, index in (("83 3b 01", "8b 03"), ("83 f9 01", "89 c8")):
        for branch, case, valid in (
                ("f6", "31 c0 c3", True),
                ("f6", "retry", True),              # case 0 is the default itself
                ("f6", "eb d8", True),              # retry from a case too
                ("f6", "45 31 c0 eb d5", False),    # case clobbers the hoisted base
                ("f6", "eb e2", False),             # bypass the check on a back edge
                ("f7", "31 c0 c3", False),          # middle of TEST
                ("01", "31 c0 c3", False)):         # middle of the selector load
            data = fixture()
            emit(data, 0, "4c 8d 05 f9 0f 00 00 48 89 d3 45 85 c9 74 70 "
                 f"{guard} 77 {branch} {index} 49 63 04 80 4c 01 c0 ff e0")
            first = 0x100a if case == "retry" else 0x1030
            if case != "retry":
                emit(data, 0x30, case)
            emit(data, 0x40, "b8 07 00 00 00 c3")
            struct.pack_into("<ii", data, 0x400, first-0x2000, 0x1040-0x2000)
            path.write_bytes(data)
            raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                input=b"xref 1040 32\nasm func:entry 64\nexplain entry 64\nxref 1040 32\n",
                env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
            refs, listing, view, again = map(json.loads, raw.splitlines())
            assert refs == again, refs
            hits = [r["rva"] for r in refs["lines"] if r["text"] == "indirect-jump"]
            # A separate register-value walk can already prove both
            # targets on the initial ECX path. It cannot prove a memory
            # reload, or rescue a branch into an instruction interior.
            known = valid or (index == "89 c8" and branch == "f6")
            assert hits == ([0x101d] if known else []), (guard, branch, case, refs)
            if not valid:
                assert "partial" in listing["scope"], listing
            assert ("switch (" in str(view["lines"])) == valid, view
            if valid:
                assert "default:+0x100a" in str(view["lines"]), view
                assert "partial" not in listing["scope"], listing
                assert {0x100a, first, 0x1040} <= {r["rva"] for r in listing["lines"]}


def rva_retry(exe, root):
    # The default retries above the selector reload, below the image-base LEA.
    # R8 is volatile. A helper on the back edge can destroy this address.
    path = root / "rva-retry.exe"
    for branch, arm, helper, valid in (
            ("f6", "31 c0 c3", "c3", True),
            ("f6", "eb dc", "c3", True),
            ("f6", "e8 7b000000 eb d7", "89 c8 c3", True),
            ("f6", "e8 7b000000 eb d7", "45 31 c0 c3", False),
            ("f6", "45 31 c0 eb d9", "c3", False),
            ("f6", "eb e6", "c3", False),
            ("f7", "31 c0 c3", "c3", False)):
        data = fixture()
        emit(data, 0, "48 8d 52 04 4c 8d 05 f5 ef ff ff 48 89 d3 45 85 c9 74 6c "
             f"83 3b 01 77 {branch} 8b 03 41 8b 8c 80 00 20 00 00 49 03 c8 ff e1")
        emit(data, 0x30, arm)
        emit(data, 0x40, "b8 07000000 c3")
        emit(data, 0xb0, helper)
        struct.pack_into("<II", data, 0x400, 0x1030, 0x1040)
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"xref 1040\nasm func:entry 64\nexplain entry 64\nexplain 1025[*] 8\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, listing, view, table = map(json.loads, result.splitlines())
        hits = [r["rva"] for r in refs["lines"] if r["text"] == "indirect-jump"]
        assert hits == ([0x1025] if valid else []), (branch, arm, helper, refs)
        assert ("partial" not in listing["scope"]) == valid, listing
        assert ("switch (" in str(view["lines"])) == valid, view
        if valid:
            assert "default:+0x100e" in str(view["lines"]), view
            assert table["scope"] == "switch; 2 slots", table
            assert {0x100e, 0x1030, 0x1040} <= {r["rva"] for r in listing["lines"]}


def hoisted_rva_retry(exe, root):
    # A retry skips the original range comparison and enters at
    # MOVSXD. The image register is defined before the guard block.
    path = root / "hoisted-rva.exe"
    for arm, resume, valid in (
            ("b9 01000000", 0x25, True),
            ("48 c7 c1 02000000", 0x25, True),
            ("b9 03000000", 0x25, False),
            ("b9 ffffffff", 0x25, False),
            ("31 f6 b9 01000000", 0x25, False),
            ("b9 01000000", 0x28, False)):
        data = fixture()
        emit(data, 0, "48 8d 35 f9 ef ff ff 44 89 c7 eb 14")
        emit(data, 0x20, "83 f9 02 77 3b 48 63 c9 8b 94 8e 00 20 00 00 48 01 f2 ff e2")
        emit(data, 0x40, arm + " eb %02x" % ((resume - 0x42 - len(bytes.fromhex(arm))) & 255))
        for at in (0x50, 0x58, 0x60):
            emit(data, at, "c3")
        struct.pack_into("<III", data, 0x400, 0x1040, 0x1050, 0x1058)
        path.write_bytes(data)
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 1\nexplain 1032[*] 4\nxref 1050\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        listing, cases, refs = map(json.loads, raw.splitlines())
        assert (cases.get("scope") == "switch; 3 slots") == valid, cases
        assert ("partial" not in listing["scope"]) == valid, listing
        # The first visit remains valid even on a failed retry.
        assert [r["rva"] for r in refs["lines"] if r["text"] == "indirect-jump"] == [0x1032], refs


def nested_retry(exe, root):
    # Only the first case reaches the second dispatch. The inner table
    # may use its own guard and LEA, or share the outer base in R8.
    path = root / "nested-retry.exe"

    def check(arm, target, valid, local=False, third=False):
        data = fixture()
        emit(data, 0, "48 8d 52 04 4c 8d 05 f5 ef ff ff 48 89 d3 45 85 c9 74 6c "
             "83 3b 01 77 f6 8b 03 41 8b 8c 80 00 20 00 00 49 03 c8 ff e1")
        emit(data, 0x70, "b8 03000000 c3")
        struct.pack_into("<II", data, 0x400, 0x1030, 0x1050)
        if local:
            second = 0x1045
            emit(data, 0x30, "83 fa 01 77 3b 89 d0 4c 8d 15 d2 0f 00 00 49 63 0c 82 4c 01 d1 ff e1")
            emit(data, 0x50, arm)
            emit(data, 0x60, "c3")
            struct.pack_into("<ii", data, 0x410, target-0x2010, 0x1070-0x2010)
        else:
            second = 0x1044
            emit(data, 0x30, "83 7b 04 01 77 3a 8b 43 04 41 8b 8c 80 08 20 00 00 49 03 c8 ff e1")
            emit(data, 0x50, "b8 07000000 c3")
            emit(data, 0x60, "eb 1e" if third else arm)
            struct.pack_into("<II", data, 0x408, target, 0x1070)
        if third:
            struct.pack_into("<I", data, 0x4e4, 0x1100)
            emit(data, 0x80, "83 7b 08 01 77 6a 8b 43 08 41 8b 8c 80 10 20 00 00 49 03 c8 ff e1")
            emit(data, 0xb0, arm)
            emit(data, 0xc0, "c3")
            emit(data, 0xf0, "c3")
            struct.pack_into("<II", data, 0x410, 0x10b0, 0x10c0)
        path.write_bytes(data)
        cmd = ("xref 1050\nxref 1070\nasm func:entry 64\nexplain 1025[*] 8\n"
               f"explain {second:x}[*] 8\nxref 1050\n")
        if third:
            cmd += "xref 10c0\nexplain 1094[*] 8\n"
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmd.encode(),
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        outer, inner, listing, table, other, again, *extra = map(json.loads, result.splitlines())
        assert outer == again, (outer, again)
        assert ("partial" not in listing["scope"]) == valid, listing
        rows = [(outer, table, 0x1025), (inner, other, second)]
        if third:
            rows.append((*extra, 0x1094))
        for response, mapping, site in rows:
            hits = [r["rva"] for r in response["lines"] if r["text"] == "indirect-jump"]
            assert hits == ([site] if valid else []), (arm, target, response)
            assert (mapping.get("scope") == "switch; 2 slots") == valid, mapping

    for arm, target, valid in (
            ("31 c0 c3", 0x1060, True),
            ("eb ac", 0x1060, True),
            ("eb ac", 0x100e, True),
            ("45 31 c0 eb a9", 0x1060, False),
            ("eb b6", 0x1060, False),
            ("eb d4", 0x1060, False),
            ("eb d5", 0x1060, False),
            ("ff e2", 0x1060, False),
            ("c3", 0x1018, False),
            ("c3", 0x1036, False)):
        check(arm, target, valid)
    check("eb bc", 0x1060, True, local=True)
    check("eb e3", 0x1060, False, local=True)           # bypass by jump
    check("e8 e0ffffff c3", 0x1060, False, local=True)  # bypass by call
    check("c3", 0x1035, False, local=True)              # bypass by case label
    # The third table can introduce a new back edge into the first.
    check("e9 59ffffff", 0x1060, True, third=True)
    check("45 31 c0 e9 56ffffff", 0x1060, False, third=True)
    check("e9 63ffffff", 0x1060, False, third=True)
    check("ff e2", 0x1060, False, third=True)


def copied_siblings(exe, root):
    # Independent comparisons use R10D and R11D copies of ECX. A case
    # from the second table can bypass the checks on either path.
    path = root / "two-copies.exe"
    for arm, valid in (
            ("c3", True), ("eb be", True), ("eb c6", False), ("eb de", True),
            ("eb ce", False), ("eb d3", False),
            ("45 31 c0 eb db", False), ("41 89 d3 eb db", False), ("ff e1", False)):
        data = fixture()
        emit(data, 0, "85 d2 74 1c 4c 8d 05 f5 0f 00 00 41 89 ca eb 20")
        emit(data, 0x20, "4c 8d 05 e9 0f 00 00 41 89 cb eb 14")
        emit(data, 0x30, "83 f9 02 77 3b 4b 63 04 90 4c 01 c0 ff e0")
        emit(data, 0x40, "83 f9 02 77 2b 4b 63 04 98 4c 01 c0 ff e0")
        for addr in (0x50, 0x54, 0x58, 0x68, 0x6c, 0x70):
            emit(data, addr, "c3")
        emit(data, 0x60, arm)
        for off, labels in ((0, (0x1050, 0x1054, 0x1058)), (16, (0x1060, 0x1068, 0x106c))):
            struct.pack_into("<iii", data, 0x400+off, *(ip-0x2000-off for ip in labels))
        path.write_bytes(data)
        cmd = b"xref 1058\nxref 106c\nasm func:entry 64\nexplain 103c[*] 4\nexplain 104c[*] 4\n"
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmd,
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        left, right, listing, first, second = map(json.loads, result.splitlines())
        assert ("partial" not in listing["scope"]) == valid, listing
        for response, mapping, site in ((left, first, 0x103c), (right, second, 0x104c)):
            hits = [r["rva"] for r in response["lines"] if r["text"] == "indirect-jump"]
            assert hits == ([site] if valid else []), (arm, response)
            assert (mapping.get("scope") == "switch; 3 slots") == valid, mapping


def counter_entry(exe, root):
    # On the fall-through path INC/DEC clears the upper 32 bits.
    # An edge straight to CMP must independently establish them.
    path = root / "counter-entry.exe"
    for opcode in ("c1", "c9"):
        for setup, valid in (("8b ca", True), ("0f b6 0a", True), ("0f b7 ca", True),
                             ("8b 0a", True), ("48 89 d1", False), ("90 90", False),
                             ("48 8b 0a", False), ("89 d1 48 0f ba e9 25", False)):
            body = bytearray(b"\xcc" * 128)
            code = bytes.fromhex(setup + " 45 85 c0 74 02 ff " + opcode + " 83 f9 03 77 27")
            base = len(code)
            code += b"\x48\x8d\x05" + struct.pack("<i", 0x60 - base - 7)
            code += bytes.fromhex("48 63 0c 88 48 01 c1 ff e1")
            body[:len(code)] = code
            body[base+0x27] = 0xc3
            body[0x40:0x44] = b"\xc3" * 4
            struct.pack_into("<4i", body, 0x60, -32, -31, -30, -29)
            path.write_bytes(program([body])[0])
            result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                input=b"xref 1040 8\nasm func:entry 1\n",
                env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
            answer, listing = map(json.loads, result.splitlines())
            assert ("unresolved jumps" not in answer["scope"]) == valid, (setup, opcode, answer)
            assert ("partial" not in listing["scope"]) == valid, (setup, opcode, listing)
            # Even when the bypass is open the original path still leads here.
            hits = [v["rva"] for v in answer["lines"] if v["text"] == "indirect-jump"]
            assert hits == [0x1000 + base + 14], answer


def joint_dispatches(exe, root):
    # The index is copied before an unconditional branch, but the
    # guard compares the original low byte. Some sites instead receive
    # an independently checked secondary result in RDX.
    def sample(count, helpers=(), arm="31 d2 c3", last="ret", word=False, leaf=False):
        end = count * 64
        body = bytearray(b"\xcc" * end + b"\xc3" * 5 + b"\xff\xe7")
        helper = bytes.fromhex("85 c9 74 04 0f b6 11 c3 " + arm)
        data, (_, callee) = program([body, helper])
        if leaf:
            struct.pack_into("<I", data, 0x98 + 140, 12)
        section = 0x98 + 240 + 40
        _, rva, _, raw = struct.unpack_from("<IIII", data, section + 8)
        size = 64 + count * 16
        struct.pack_into("<III", data, section + 8, size, rva, size)
        data.extend(bytes(raw + size - len(data)))
        sites, guards = [], []
        for i in range(count):
            at, table = i * 64, rva + 64 + i * 16
            if i in helpers:
                code = b"\xe8" + struct.pack("<i", callee - 0x1000 - at - 5)
                code += bytes.fromhex("66 83 fa 03" if word else "80 fa 03")
                lea = bytes.fromhex("4c 8d 05")
                lookup = bytes.fromhex("49 63 0c 90 4c 01 c1")
            else:
                code = bytes.fromhex("44 0f b6 56 01 41 0f b6 ca eb 01 cc 41 80 fa 03")
                lea = bytes.fromhex("48 8d 15")
                lookup = bytes.fromhex("48 63 0c 8a 48 01 d1")
            code += b"\x0f\x87" + struct.pack("<i", 64 - len(code) - 6)
            guards.append(at + len(code))
            code += bytes.fromhex("49 ff c7") + lea
            code += struct.pack("<i", table - 0x1000 - at - len(code) - 4) + lookup
            sites.append(0x1000 + at + len(code))
            code += b"\xff\xe1"
            body[at:at + len(code)] = code
            target = at + 64
            if i == count - 1:
                target = {"back": 0, "skip": guards[0], "mid": guards[0]+1,
                          "open": end+5, "ret": end}[last]
            labels = (end+2, end+1, end+2, target)
            struct.pack_into("<4i", data, raw + 64 + 16*i, *(0x1000 + pos - table for pos in labels))
        data[512:512+len(body)] = body
        path = root / "joint.exe"
        path.write_bytes(data)
        queries = [f"xref {0x1001+end:x} 64", f"xref {0x1002+end:x} 64", "asm func:entry 1"]
        queries += [f"explain {site:x}[*] 4" for site in sites]
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=("\n".join(queries)+"\n").encode(), env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        one, two, body_view, *tables = map(json.loads, result.splitlines())
        return sites, (one, two), body_view, tables

    # Leaf helpers often have no PE runtime row. A tail leaving the
    # window or a stack write cannot borrow the proof from another exit.
    for arm, valid in (("31 d2 c3", True), ("31 d2 50 c3", False), ("eb 7c", False),
                       ("b2 01 c3", False), ("0f b6 11 e8 01 00 00 00 c3 c3", False)):
        sites, refs, listing, _ = sample(1, (0,), arm, leaf=True)
        assert ("partial" not in listing["scope"]) == valid, (arm, listing)
        for reply in refs:
            hits = [v["rva"] for v in reply["lines"] if v["text"] == "indirect-jump"]
            assert hits == (sites if valid else []), (arm, reply)

    for last in ("ret", "back", "skip", "mid", "open"):
        valid = last in ("ret", "back")
        sites, refs, listing, tables = sample(7, last=last)
        assert ("partial" not in listing["scope"]) == valid, (last, listing)
        for reply in refs:
            hits = [v["rva"] for v in reply["lines"] if v["text"] == "indirect-jump"]
            assert hits == (sites if valid else []), (last, reply)
        if valid:
            assert all(t.get("scope") == "switch; 4 slots" for t in tables), tables

    # Every normal exit must supply zero high bits. The same word
    # result works for CMP DX but cannot be bounded by CMP DL.
    for arm, word, valid in (("31 d2 c3", False, True), ("0f b7 11 c3", True, True),
                              ("0f b7 11 c3", False, False), ("b2 00 c3", False, False),
                              ("ba 00 01 00 00 c3", False, False), ("ff e2", False, False),
                              ("0f b6 11 48 0f ba ea 25 c3", False, False)):
        sites, refs, listing, tables = sample(7, (2, 5), arm, word=word)
        assert ("partial" not in listing["scope"]) == valid, (arm, word, listing)
        for reply in refs:
            hits = [v["rva"] for v in reply["lines"] if v["text"] == "indirect-jump"]
            assert hits == (sites if valid else []), (arm, word, reply)
        if valid:
            for table in tables:
                assert table["scope"] == "switch; 4 slots", table
                assert [v["rva"] for v in table["lines"]][:3] == [0x11c2, 0x11c1, 0x11c2], table


def sibling_tables(exe, root):
    # Separate incoming bounds, separate table bases. All five dispatches
    # normally end at the same two terminal instructions. The third table
    # can open a new path into the second, bypassing its check.
    path = root / "sibling.exe"
    for bypass in (False, True):
        data = fixture()
        struct.pack_into("<I", data, 0x4e4, 0x1100)
        emit(data, 0x50, "85 ff 74 02 0f 0b c3")
        emit(data, 0x60, "b9 7f 00 00 00 eb 29")  # unchecked ecx -> +0x90
        for i in range(5):
            guard, dispatch = i * 16, 0x80 + i * 16
            table = 0x2000 + i * 16
            emit(data, guard, f"8d 4a {256-8*(i+1):02x} 83 f9 03 0f 86 74 00 00 00 90 90 90 90")
            emit(data, dispatch, "48 8d 05 " + struct.pack("<i", table-0x1000-dispatch-7).hex()
                 + " 48 63 0c 88 48 01 c1 ff e1")
            extra = 0x1060 if bypass and i == 2 else 0x1054
            struct.pack_into("<4i", data, 0x400+i*16, *(r-table for r in (0x1054, 0x1056, extra, 0x1056)))
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"xref 1054 32\nxref 1056 32\nxref 1060 32\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        trap, ret, other = map(json.loads, result.splitlines())
        expected = [0x108e + i*16 for i in range(5) if i != 1 or not bypass]
        for answer in (trap, ret):
            assert answer["coverage"] == "partial", answer
            assert [r["rva"] for r in answer["lines"] if r["text"] == "indirect-jump"] == expected, answer
        assert [r["rva"] for r in other["lines"]] == ([0x10ae] if bypass else []), other

        # A sibling can invalidate a previous bound. Exercise discovery
        # through both the full body and the compact control-flow listing.
        for first in (b"asm func:entry 1\nexplain entry 64\n",
                      b"explain entry 64\nasm func:entry 1\n"):
            got = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                input=first+b"explain 109e[*] 5\nexplain 10ae[*] 5\n", timeout=20)
            left, right, second, third = map(json.loads, got.splitlines())
            for view in (left, right):
                assert ("partial" in view["scope"]) == bypass, view
            assert ("selector range unproven" in second["scope"]) == bypass, second
            assert [v["rva"] for v in second["lines"]] == [0x1054, 0x1056]*2, second
            assert [v["rva"] for v in third["lines"]] == [
                0x1054, 0x1056, 0x1060 if bypass else 0x1054, 0x1056], third


def cold_frame(flavor="ok"):
    data = fixture()
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<6I", data, 0x4e0, 0x1000, 0x1080, 0x2080, 0x1080, 0x10b0, 0x20a0)
    # Hot code pushes RBX and allocates 32 bytes. The cold range has
    # no prologue and records RBX at +32 within the 40-byte frame.
    data[0x480:0x48c] = bytes.fromhex("19 05 02 00 05 32 01 30 d0 10 00 00")
    data[0x4a0:0x4b0] = bytes.fromhex("19 00 03 00 00 34 04 00 00 42 00 00 d0 10 00 00")
    struct.pack_into("<iii", data, 0x400, *(p-0x2000 for p in (0x1030, 0x1090, 0x10a0)))
    emit(data, 0, "53 48 83 ec 20 83 f9 02 0f 87 82000000 89 c8 48 8d 15 e90f0000 "
         "48 63 04 82 48 01 d0 ff e0")
    for at in (0x30, 0x80, 0x90, 0xa0):
        emit(data, at, "b8 31 c0 90 90 48 83 c4 20 5b c3")
    emit(data, 0xd0, "c3 c3")
    if flavor == "middle":
        struct.pack_into("<i", data, 0x408, 0x10a1-0x2000)
    elif flavor == "unlinked":
        data[0x20a] = 0x22
        struct.pack_into("<i", data, 0x404, 0x1030-0x2000)
    else:
        changes = {"save": (0x4a6, 3), "allocation": (0x4a9, 0x32), "prologue": (0x4a1, 1),
                   "handler": (0x4ac, 0xd1), "overwrite": (0x200, 0x56), "offset": (0x4a4, 1),
                   "register": (0x4a5, 0x64)}
        if flavor in changes:
            off, v = changes[flavor]
            data[off] = v
    return data


def scheduled_frame(before="", after=""):
    data = fixture()
    struct.pack_into("<iii", data, 0x400, *(p-0x2000 for p in (0x1040, 0x1050, 0x1060)))
    # CMP and the leaf dispatch can be separated by unrelated work.
    code = bytes.fromhex("89 c8 83 f8 02 77 69 " + before + " 48 8d 15")
    code += struct.pack("<i", 0x2000 - 0x1004 - len(code))
    code += bytes.fromhex("48 63 04 82 48 01 d0 " + after + " ff e0")
    data[0x200:0x200 + len(code)] = code
    for at in (0x40, 0x50, 0x60, 0x70):
        emit(data, at, "48 89 c8 c3")
    return data, 0x1000 + len(code) - 2


def guard_tables(exe, root):
    path = root / "case-guards.exe"
    def sample(kind):
        data = fixture()
        slots = (0x40, 0x48, 0x48, 0x48, 0x50, 0x40)
        if kind == "large":
            slots = (0x40, 0x48)*12
        emit(data, 0, "89 c8 83 f8 %02x 77 69 48 8d 15 f2 0f 00 00 "
             "48 63 04 82 48 01 d0 ff e0" % (len(slots)-1))
        for i, off in enumerate(slots):
            struct.pack_into("<i", data, 0x400+4*i, off-0x1000)
        emit(data, 0x40, "31 c0 " + {"repeat": "eb bc", "mixed": "eb 04"}.get(kind, "eb 1c"))
        emit(data, 0x48, "ff c0 eb 14")
        emit(data, 0x50, "eb 0e" if kind == "shared" else "c3")
        emit(data, 0x60, "31 c9 c3")
        emit(data, 0x70, "c3")
        path.write_bytes(data)

    def ask(cmd, compact):
        return list(map(json.loads, subprocess.check_output(
            [exe, path, "--json=v1", "--session" if compact else "--session=full", "--gpu=off"],
            input=cmd.encode(), timeout=20).splitlines()))

    for kind in ("ordinary", "mixed", "repeat", "shared", "large"):
        sample(kind)
        for compact in (True, False):
            a,b,c,d,e,f,h = ask("guards 1048 1\nnext\nguards 1048 24\nguards 1042 4\n"
                                "guards 1060 4\nguards 1015 1\nguards 1048 1\n", compact)
            assert a["limited"] and a["lines"]+b["lines"] == c["lines"], (kind, a, b, c)
            assert a["lines"] == h["lines"] and a["lines"][0]["rva"] == 0x1015, (kind, a, h)
            first = a["lines"][0]["text"]
            prefix = "case eax@+0x1002 "
            assert not any(row["rva"] == 0x1015 for row in f["lines"]), f
            if kind == "large":
                assert first == prefix + "[1,3,5,7,9,11,13,15,... +4 slots]", first
                continue
            assert d["lines"][0]["text"] == prefix + "[0,5]", d
            if kind == "mixed":
                assert first == prefix + "[1..3] via [0,5]", first
            elif kind == "repeat":
                assert first == "before retest " + prefix + "[1..3]", first
                assert e["lines"][0]["text"] == "before retest via " + prefix + "[1..3]", e
            else:
                assert first == prefix + "[1..3]", first
            if kind == "shared":
                assert not any("case " in row["text"] for row in e["lines"]), e
            elif kind != "repeat":
                assert e["lines"][0]["text"] == "via " + prefix + "[0..3,5]", e
            _, jump = ask("guards 1048 1\nasm @1 1\n", compact)
            assert jump["lines"][0]["rva"] == 0x1015 and "jmp" in str(jump), jump
            _, arm = ask("guards 1048 1\nexplain @1[1] 1\n", compact)
            assert arm["lines"][0]["rva"] == 0x1048, arm


def restored_tables(exe, root):
    path = root / "exit.dll"

    def check(prefix, info, restore, exact, before="", dest=0x1080, leaf="", imported=None):
        data = fixture()
        struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 24)
        struct.pack_into("<6I", data, 0x4e0, 0x1000, 0x1080, 0x2080, 0x1080, 0x10a0, 0x20a0)
        unwind = bytes.fromhex(info)
        data[0x480:0x480 + len(unwind)] = unwind
        data[0x4a0:0x4a4] = bytes.fromhex("01 00 00 00")
        struct.pack_into("<iii", data, 0x400, *(p-0x2000 for p in (0x1040, 0x1048, 0x1050)))
        head = bytes.fromhex(prefix + " 4c 8d 05")
        head += struct.pack("<i", 0x2000 - 0x1004 - len(head))
        head += bytes.fromhex("89 c8 85 d2 74 01 90 " + before)
        emit(data, 0, head.hex() + " eb %02x" % (0x20 - len(head) - 2))
        emit(data, 0x20, "83 f8 02 77 3b 49 63 04 80 4c 01 c0 ff e0")
        for at in (0x40, 0x48, 0x50):
            emit(data, at, "eb %02x" % (0x60 - at - 2))
        if imported:
            from test_native_call_inputs import add_crt_import
            add_crt_import(data, "ucrtbase.dll", "strlen",
                           delayed=imported == "delayed")
            slot = 0x2168 if imported == "missing" else 0x2160
            leaf = "ff25 " + struct.pack("<i", slot - 0x10a6).hex()
        if leaf:
            dest = 0x10a0
            emit(data, 0xa0, leaf)
        tail = bytes.fromhex(restore)
        emit(data, 0x60, tail.hex() + " eb %02x" % (dest - 0x1062 - len(tail)))
        emit(data, 0x80, "b8 07 00 00 00 c3")
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"explain 102c[*] 12\nxref 1050\nasm func:entry 100\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        page, refs, listing = map(json.loads, result.splitlines())
        assert page.get("scope", "").startswith("switch;") == exact, (prefix, restore, leaf, page)
        assert [r["rva"] for r in page["lines"]] == [0x1040, 0x1048, 0x1050], page
        assert [r["rva"] for r in refs["lines"]] == [0x102c], refs
        assert ("partial" not in listing["scope"]) == exact, (prefix, restore, leaf, listing)

    # Check a complete register save without a SUB, an allocation without
    # a saved GPR, and a function with no local frame.
    save = "01 01 01 00 01 60"
    pair = "01 02 02 00 02 70 01 60"
    space = "01 04 01 00 04 42"
    empty = "01 00 00 00"
    check("56", save, "5e", True)
    check("56", save, "5f", False)
    check("56", save, "5e", False, before="50")
    check("56", save, "5e", False, dest=0x1081)
    check("56", "01 01 01 00 01 70", "5e", False)
    check("56 57", pair, "5f 5e c5 f8 77", True)
    check("56 57", pair, "5e 5f", False)
    check("48 83 ec 28", space, "48 83 c4 28", True)
    check("48 83 ec 28", space, "48 83 c4 20", False)
    check("48 83 ec 28", space, "48 83 c4 28", False, before="48 83 c4 28")
    check("56 48 83 ec 20", "01 05 02 00 05 32 01 60", "48 83 c4 20 5e", True)
    check("56 48 83 ec 20", "01 05 02 00 05 32 01 70", "48 83 c4 20 5e", False)
    # Opposite mnemonics with the same signed immediate must adjust
    # exactly the number of bytes recorded in the unwind row.
    signed = "01 05 02 00 05 f2 01 60"
    check("56 4883c480", signed, "4883ec80 5e", True)
    check("56 4883c480", signed, "4881c480000000 5e", True)
    check("56 4883c480", signed, "4883c480 5e", False)
    check("56 4883c480", signed, "4883ec80 5f", False)
    check("56 4883c480", signed.replace("f2", "e2"), "4883ec80 5e", False)
    # A saved RBP can hold the pre-allocation RSP even when the
    # unwind row does not establish a frame register.
    local = "48895c2408 55 4889e5 4883ec60"
    info = "01 0d 04 00 0d 34 0e 00 0d b2 06 50"
    tail = "488b5c2470 4883c460 5d"
    check(local, info, tail, True)
    check(local, info.replace("0e 00", "0d 00"), tail, False)
    check(local.replace("4889e5", "4889ec"), info, tail, False)
    check(local, info, tail.replace("5d", "5b"), False)
    check("", empty, "", True)
    check("", empty, "", False, before="48 89 cc")
    check("", empty, "", False, before="50")

    # A frame pointer after SUB and nonvolatile XMM saves must match
    # their concrete instructions, including the bias of each slot.
    frame = "55 4883ec30 488d6c2420"
    info = "01 0a 03 25 0a03 0552 0150 0000"
    restore = "4883c430 5d"
    check(frame, info, restore, True)
    check(frame, info.replace("25", "15"), restore, False)
    check(frame, info, "4883c430 5b", False)
    check(frame, info, restore, False, before="50")
    spill = "01 0e 05 25 0e68 0200 0a03 0552 0150 0000"
    check(frame + " 0f297500", spill, "0f287500 " + restore, True)
    check(frame + " 0f2975f0", spill, "0f2875f0 " + restore, False)
    for kind in ("ordinary", "delayed", "missing"):
        check(frame, info, restore, kind == "ordinary", imported=kind)

    # Without a runtime record the external function must have a closed
    # local graph. A single unverified arm invalidates the exit proof.
    for leaf, exact in (
        ("85 c9 74 03 8b 01 c3 31 c0 c3", True),
        ("85 c9 74 04 ff c9 75 fc 31 c0 c3", True),
        ("85 c9 74 03 8b 01 c3 ff e0", False),
        ("85 c9 74 01 8b 01 c3", False),
        ("85 c9 74 03 8b 01 c3 50 c3", False),
        ("89 01 c3", False),
        ("66 0f ef f6 c3", False),
        ("31 db c3", False),
        ("c2 08 00", False),
    ):
        check("56", save, "5e", exact, leaf=leaf)


def separated_cases(exe, root):
    path = root / "separated.exe"

    def query(data, commands):
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=commands.encode(), env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        return list(map(json.loads, result.splitlines()))

    for flavor in ("ok", "middle", "unlinked", "save", "allocation", "handler", "offset",
                   "overwrite", "prologue", "register"):
        page, refs, arm, listing = query(cold_frame(flavor),
            "explain 101e[*] 12\nxref 10a0\nexplain 101e[2] 5\nasm func:entry 128\n")
        valid = flavor == "ok"
        assert page.get("scope", "").startswith("switch;") == valid, (flavor, page)
        assert [row["rva"] for row in refs["lines"]] == ([0x101e] if valid else []), (flavor, refs)
        assert all(row["rva"] < 0x1080 for row in listing["lines"]), listing
        if valid:
            assert [row["rva"] for row in page["lines"]] == [0x1030, 0x1090, 0x10a0], page
            assert arm["lines"][0]["rva"] == 0x10a0 and "outside primary" in arm["scope"], arm

    for before, after, product in (
            ("48 69 c9 38 01 00 00", "0f 28 f0", "rcx*=312"),
            ("6b c9 0d", "c5 f8 28 f0", "ecx*=13"),
            ("48 69 c0 38 01 00 00", "", ""),  # subscript overwritten
            ("48 f7 e9", "", ""),              # implicit RDX:RAX
            ("", "48 0f af c1", ""),          # target overwritten
            ("", "66 48 0f 7e c0", "")):      # vector to the target GPR
        data, pc = scheduled_frame(before, after)
        page, view, refs = query(data, f"explain {pc:x}[*] 12\nexplain entry 64\nxref 1050\n")
        assert page.get("scope", "").startswith("switch;") == bool(product), (before, after, page)
        assert [r["rva"] for r in refs["lines"]] == ([pc] if product else []), (before, after, refs)
        if product:
            text = str(view["lines"])
            assert text.index(product) < text.index("xmm6") < text.index("switch ("), view


def filtered_index(exe, root):
    # A flag-only test precedes a branch immediately followed by MOVSXD.
    # The earlier CMP must bound the full index on every incoming path.
    def check(at=0, patch="", valid=True):
        data = fixture()
        emit(data, 0, "48 8d 3d f9 0f 00 00 e8 94000000 48 83 f8 01 77 3e 48 0f a3 c3 73 38 "
             "48 63 04 87 48 01 f8 ff e0")
        emit(data, 0x30, "31 c0 c3")
        emit(data, 0x40, "e8 6b000000 c3")
        emit(data, 0x50, "b8 02000000 c3")
        emit(data, 0xa0, "48 8b 01 c3")
        emit(data, 0xb0, "8b c1 c3")
        struct.pack_into("<ii", data, 0x400, 0x1030 - 0x2000, 0x1040 - 0x2000)
        emit(data, at, patch)
        path = root / ("filter-" + patch.replace(" ", "") + ".exe")
        path.write_bytes(data)
        output = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"explain 101f[*] 8\nxref call:10b0\nexplain call:1040 1\nasm func:entry 128\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        table, refs, call, listing = map(json.loads, output.splitlines())
        assert table.get("scope", "").startswith("switch;") == valid, table
        assert ("partial:" not in listing["scope"]) == valid, listing
        if valid:
            assert [r["rva"] for r in table["lines"]] == [0x1030, 0x1040], table
            assert [r["rva"] for r in refs.get("lines", [])] == [0x1040], refs
            assert "error" not in call, call
            assert any(r["rva"] == 0x1040 for r in listing["lines"]), listing

    check()
    check(0x30, "48 8b 02 48 83 f8 01 76 d9 c3")
    # No comparison, missing branch, comparison of EAX only, then back
    # edges with an out-of-range index, a new base or an unchecked load.
    for at, patch in ((12, "90 90 90 90"), (0x10, "90 90"), (12, "90 83 f8 01"),
                      (0x30, "b8 02000000 eb db"), (0x30, "31 ff eb de"),
                      (0x30, "48 8b 02 eb dd")):
        check(at, patch, False)


def paired_selectors(exe, root):
    # Save CX and its zero extension separately. An alternative spelling
    # loads a dword argument once, then saves the full zeroed register.
    ordinary = "0f b7 c1 66 89 4c 24 2e 48 89 44 24 20"
    word = "66 83 7c 24 2e 02"

    def check(seed=ordinary, guard=word, repeat=None, state="full"):
        data = fixture()
        emit(data, 0, "48 83 ec 48 48 8d 3d f5 0f 00 00")
        n = len(bytes.fromhex(seed))
        assert n <= 21
        emit(data, 0x0b, seed + " 90" * (21-n))
        emit(data, 0x20, guard + " 77 48 48 8b 44 24 20 48 63 04 87 48 01 f8 ff e0")
        for at in (0x40, 0x50, 0x70):
            emit(data, at, f"b8 {at:02x}000000 48 83 c4 48 c3")
        if repeat is not None:
            back = (0x20-0x50-len(bytes.fromhex(repeat))-2) & 255
            emit(data, 0x50, repeat + f" eb {back:02x}")
        emit(data, 0x60, "e8 4b000000 48 83 c4 48 c3")
        emit(data, 0xb0, "8b c1 c3")
        emit(data, 0xc0, "89 11 c3")
        struct.pack_into("<iii", data, 0x400, *(x-0x2000 for x in (0x1040, 0x1050, 0x1060)))
        path = root / "paired.exe"
        path.write_bytes(data)
        output = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"explain 1034[*] 8\nxref 1060\nexplain call:1060 1\nasm func:entry 128\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        table, refs, call, listing = map(json.loads, output.splitlines())
        scope = table.get("scope", "")
        assert scope.startswith("switch;") == (state == "full"), (seed, repeat, table)
        assert scope.startswith("possible switch") == (state == "partial"), (seed, repeat, table)
        assert ("partial" in listing["scope"]) == (state != "full"), listing
        assert [r["rva"] for r in refs.get("lines", [])] == ([0x1034] if state == "full" else []), refs
        assert ("error" not in call) == (state != "none"), (seed, repeat, call)

    check()
    check(repeat="")
    check("48 8d 6c 24 10 0f b7 c1 66 89 4d 1e 48 89 44 24 20")
    check("8b 44 24 78 48 89 44 24 20", "90 83 7c 24 78 02", "31 c0")
    check(ordinary + " 6a 01 41 5f")
    check(ordinary + " 6a 01 89 4c 24 28 58", state="none")
    # Different source, uncleared high bits, short register overwrite,
    # overlapping slot, a bypass and a potential alias before dispatch.
    for seed in (ordinary.replace("4c", "54"), ordinary.replace("0f b7 c1", "48 89 c8"),
                 ordinary.replace("48 89", "b4 01 48 89"), ordinary.replace("24 20", "24 2a"),
                 "85 d2 74 11 " + ordinary, ordinary + " 89 11"):
        check(seed, state="none")
    for repeat in ("c6 44 24 26 01", "c6 44 24 2f 00", "31 ff", "eb d6"):
        check(repeat=repeat, state="none")
    # The first visit is proved. Unknown aliases on later visits leave
    # the graph partial and must not publish a reverse jump edge.
    for repeat in ("89 11", "e8 6b000000"):
        check(repeat=repeat, state="partial")


def local_spills(exe, root):
    path = root / "local-spills.exe"

    def check(helper="89 0a c3", expose="", body="b8 01000000", valid=True,
              other="89 0a c3", helper_unwind="01 00 00 00"):
        data = fixture()
        emit(data, 0, "57 48 83 ec 40 48 8d 3d f4 0f 00 00 "
             "0f b7 c1 66 89 4c 24 2e 48 89 44 24 20")
        emit(data, 0x19, expose + " 90" * (7-len(bytes.fromhex(expose))))
        emit(data, 0x20, "66 83 7c 24 2e 02 77 48 48 8b 44 24 20 48 63 04 87 48 01 f8 ff e0")
        emit(data, 0x40, "41 b8 04000000 e8 65000000 eb 23")
        emit(data, 0x50, "e8 6b000000 eb c9")
        emit(data, 0x60, body + " eb 09")
        emit(data, 0x70, "48 83 c4 40 5f c3")
        emit(data, 0xb0, "44 89 c0 c3")
        emit(data, 0xc0, helper)
        emit(data, 0xe0, other)
        struct.pack_into("<iii", data, 0x400, *(x-0x2000 for x in (0x1040, 0x1050, 0x1060)))
        struct.pack_into("<II", data, 0x98+136, 0x20d0, 36)
        for n, row in enumerate(((0x1000, 0x1076, 0x2080), (0x10c0, 0x10e0, 0x2088),
                                 (0x10e0, 0x1100, 0x2090))):
            struct.pack_into("<III", data, 0x4d0+12*n, *row)
        data[0x480:0x488] = bytes.fromhex("01 05 02 00 05 72 01 70")
        info = bytes.fromhex(helper_unwind)
        data[0x488:0x488+len(info)] = info
        data[0x490:0x494] = bytes.fromhex("01 00 00 00")
        path.write_bytes(data)
        output = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"explain call:1046 1\nasm func:entry 1\nxref 1040\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        call, listing, refs = map(json.loads, output.splitlines())
        assert "table bounds proven on known paths only" in listing["scope"], listing
        assert not refs.get("lines"), refs
        assert ("[prior r8d=4@+0x1040]" in call["lines"][0]["text"]) == valid, (helper, call)

    check()
    check("89 44 24 24 c3")
    # A partial overlap or any alternate path into an overlap is enough.
    check("89 44 24 25 c3", valid=False)
    check("85 c0 74 03 89 0a c3 89 44 24 28 c3", valid=False)
    check("89 44 8c 04 c3", valid=False)
    check("0f ab 44 24 18 c3", valid=False)
    check("89 44 24 28 c3", valid=False)
    check("48 8d 44 24 28 89 08 c3", valid=False)
    check("48 89 e0 89 48 28 c3", valid=False)
    check("89 0a c2 0800", valid=False)
    check("89 0a ff e0", valid=False)
    check(expose="48 8d 54 24 20", valid=False)
    check(expose="48 8d 6c 24 20", valid=False)
    # Tail jumps reuse the same caller area.
    check(helper="e9 1b000000")
    check(helper="e9 1b000000", other="89 44 24 28 c3", valid=False)
    # A direct edge skipping the setter blocks this particular write.
    check(body="eb e4 90 90 90", valid=False)
    # SUB RSP,40 moves the header of the protected area by exactly 40.
    alloc = "01 04 01 00 04 42 00 00"
    helper = "48 83 ec 28 89 44 24 4c 48 83 c4 28 c3"
    check(helper, helper_unwind=alloc)
    check(helper, valid=False)
    check(helper.replace("4c", "4d"), helper_unwind=alloc, valid=False)
    nested = "48 83 ec 28 e8 17000000 48 83 c4 28 c3"
    check(nested, helper_unwind=alloc, other="89 44 24 2c c3")
    check(nested, helper_unwind=alloc, other="89 44 24 30 c3", valid=False)


def guarded_tables(exe, root):
    path = root / "guarded.exe"

    def check(data, valid=True):
        path.write_bytes(data)
        output = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"xref call:10b0\nexplain call:1050 1\nasm func:entry 128\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, call, listing = map(json.loads, output.splitlines())
        assert [r["rva"] for r in refs.get("lines", [])] == ([0x1050] if valid else []), refs
        assert ("error" not in call) == valid, call
        assert any(r["rva"] == 0x1050 for r in listing["lines"]) == valid, listing

    def sample(code, branch=0x75, setup="4c 8d 52 10"):
        data = fixture()
        header = bytes.fromhex(code)
        n = len(header)
        assert n + 4 <= 0x20
        data[0x200:0x204+n] = header + bytes([branch, 0x76-n, 0xeb, 0x1c-n])
        addr = 0x20 + len(bytes.fromhex(setup))
        emit(data, 0x20, setup + " 4c 8d 05 " + struct.pack("<i", 0x1000-addr-7).hex()
             + " 49 63 0c 88 4c 01 c1 ff e1")
        for at in (0x40, 0x48, 0x78):
            emit(data, at, "c3")
        emit(data, 0x50, "e8 5b000000 c3")
        emit(data, 0xb0, "8b c1 c3")
        struct.pack_into("<3i", data, 0x400, *(x-0x2000 for x in (0x1040, 0x1048, 0x1050)))
        return data

    # The byte bound arrives at MOVZX on a taken branch. A different
    # input, signed check, skipped load or a bypass must not bound RAX.
    for jump, copy, bypass, valid in (
            ("76 14", "0f b6 c1", "", True), ("76 14", "0f b6 c2", "", False),
            ("7e 14", "0f b6 c1", "", False), ("76 17", "0f b6 c1", "", False),
            ("76 14", "0f b6 c1", "eb 12", False)):
        data = sample("")
        emit(data, 0, "4c 8d 05 f9 0f 00 00 80 f9 02 " + jump + " " + bypass + " c3")
        emit(data, 0x20, copy + " 49 63 04 80 4c 01 c0 ff e0")
        check(data, valid)

    # The checked branch lands on the indexed load, or a qword copy
    # survives a comparison of the original. A dword test of a qword,
    # partial overwrite or a second unguarded arrival is insufficient.
    for save, test, branch, valid in (
            ("", "48 83 f9 02", "76", True),
            ("48 89 d1", "48 83 fa 02", "76", True),
            ("48 89 d1 49 89 ca", "49 83 fa 02", "76", True),
            ("48 89 d1 89 d2", "48 83 fa 02", "76", False),
            ("48 89 d1 b1 09", "48 83 fa 02", "76", False),
            ("48 89 d1", "83 fa 02", "76", False),
            ("48 89 d1", "48 83 fa 02", "7e", False),
            ("", "48 83 f9 02", "76", False)):
        data = sample("")
        prefix = f"4c 8d 05 f9 0f 00 00 {save} {test} {branch}"
        delta = 0x1f - len(bytes.fromhex(prefix))
        bypass = f"eb {delta-2:02x}" if not valid and not save else "c3"
        emit(data, 0, f"{prefix} {delta:02x} {bypass}")
        emit(data, 0x20, "49 63 0c 88 4c 01 c1 ff e1")
        check(data, valid)

    # The in-range branch reloads a field after skipping the other
    # path. A different address, partial check or unchecked back edge
    # must not establish a complete table or an unconditional call.
    for cmp, branch, read, retry, valid in (
            ("83 79 f0 02", "76", "8b 41 f0", "c3", True),
            ("83 79 f0 03", "72", "48 8d 72 08 8b 41 f0", "eb c5", True),
            ("66 83 79 f0 02", "76", "0f b7 41 f0", "c3", True),
            ("80 79 f0 02", "76", "0f b6 41 f0", "c3", True),
            ("83 79 f0 02", "7e", "8b 41 f0", "c3", False),
            ("83 79 f0 02", "76", "8b 41 f4", "c3", False),
            ("83 79 f0 02", "76", "8b 42 f0", "c3", False),
            ("83 79 f0 02", "76", "b1 03 8b 41 f0", "c3", False),
            ("83 79 f0 02", "76", "89 02 8b 41 f0", "c3", False),
            ("83 79 f0 02", "76", "e8 53000000 8b 41 f0", "c3", False),
            ("83 79 f0 02", "76", "45 31 c0 8b 41 f0", "c3", False),
            ("66 83 79 f0 02", "76", "8b 41 f0", "c3", False),
            ("83 79 f0 02", "76", "8b 41 f0", "eb de", False)):
        data = sample("")
        delta = 0x20-9-len(bytes.fromhex(cmp))
        emit(data, 0, f"4c 8d 05 f9 0f 00 00 {cmp} {branch} {delta:02x} c3")
        emit(data, 0x20, read + " 49 63 04 80 4c 01 c0 ff e0")
        emit(data, 0x40, retry)
        check(data, valid)

    # A merged selector may come from a dword write or a sign-extended
    # PUSH immediate. A stored-over word or a different stack depth must
    # not supply a zero-extended index.
    for before, valid in (("6a 02 59", True), ("68 01000000 85 d2 59", True),
                          ("6a 02 88 14 24 59", False), ("6a 02 48 83 c4 08 59", False),
                          ("6a 02 50 59", False), ("6a 02 74 01 50 59", True),  # ZF still set
                          ("6a 02 85 db 74 01 50 59", False)):
        data = sample("")
        emit(data, 0, "85 d2 74 0c 89 d1 eb 18")
        raw = bytes.fromhex(before)
        emit(data, 0x10, before + f" eb {14-len(raw):02x}")
        emit(data, 0x20, "83 f9 02 77 53 4c 8d 05 d4 0f 00 00 49 63 0c 88 4c 01 c1 ff e1")
        check(data, valid)

    # A stack-probe helper preserves a byte selector in R11. A modified
    # copy with even a one-byte clobber fails the all-path check.
    probe = ("51 50 48 3d 00100000 48 8d 4c 24 18 72 19 48 81 e9 00100000 "
             "48 83 09 00 48 2d 00100000 48 3d 00100000 77 e7 48 29 c1 48 83 09 00 58 59 ")
    for tail, valid in (("c3", True), ("41 b3 04 c3", False)):
        data = sample("")
        emit(data, 0, "44 0f b6 19 b8 10100000 e8 b2 00 00 00 eb 10")
        emit(data, 0x20, "41 80 fb 02 77 52 4c 8d 05 d3 0f 00 00 4b 63 0c 98 4c 01 c1 ff e1")
        emit(data, 0xc0, probe + tail)
        check(data, valid)

    # Direct helper with more than one return. Even a conditional byte
    # write into the table base invalidates the preserved register.
    for leaf, valid in (("c3", True), ("41 b0 01 c3", False), ("45 31 c0 c3", False),
                        ("6a 08 58 c3", True), ("6a 08 41 58 c3", False),
                        ("6a 08 c3", False), ("ff d3 c3", False)):
        data = sample("")
        struct.pack_into("<I", data, 0x98 + 140, 24)
        struct.pack_into("<III", data, 0x4ec, 0x1080, 0x10a0, 0)
        emit(data, 0, "4c 8d 05 f9 0f 00 00 e8 74 00 00 00 83 f8 02 77 67 "
             "89 c0 49 63 04 80 4c 01 c0 ff e0")
        emit(data, 0x80, "85 d2 75 03 89 d0 c3 " + leaf)
        check(data, valid)

    # SETB after a full definition of ECX, then AND with an unknown
    # byte. Only a nonzero result proves the pre-mask comparison.
    below = "89 c9 83 f9 03 0f 92 c0 "
    check(sample(below+"22 02 3c 01"))
    check(sample(below+"22 02", 0x74))
    check(sample(below+"20 c2 80 fa 01"))
    check(sample(below+"0f b6 d0 85 d2", 0x74))
    check(sample("48 83 f9 02 0f 96 c0 22 02 84 c0", 0x74))
    check(sample("89 c9 83 f9 03 0f 93 c0 84 c0"))
    check(sample(below+"22 02 3c 01", 0x74), False)
    check(sample("83 f9 03 0f 92 c0 22 02 3c 01"), False)  # unknown upper half of RCX
    check(sample("89 c9 83 f9 03 0f 9c c0 22 02 3c 01"), False)  # signed
    check(sample("85 d2 74 1c "+below+"84 c0", 0x74), False)  # bypass
    for tail in ("85 c0", "8b 09 84 c0", "8a 02 84 c0", "22 02 85 d2", "88 cd 84 c0"):
        check(sample(below+tail, 0x74), False)  # high bits, replaced index, byte, flags or CH

    # A one-based tag from three predecessors. A singleton or sparse
    # set can reach the call at slot 2 without implying a dense table.
    # Underflow leaves an open path, never an extra edge.
    for x, y, z in ((1, 2, 3), (1, 3, 2), (1, 1, 3), (2, 3, 3), (3, 3, 3),
                    (1, 2, 0), (0, 3, 3), (1, 2, 2), (0, 0, 0)):
        data = sample("", setup="48 ff c9")
        emit(data, 0, f"b9 {x:02x}000000 85 d2 74 17 b9 {y:02x}000000 85 ff 74 0e b9 {z:02x}000000 eb 07")
        tags = set((x, y, z))
        check(data, 3 in tags)
        result = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
            input=b"xref 1040\nxref 1048\nxref 1050\nexplain 1031[*] 8\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        *edges, cases = map(json.loads, result.splitlines())
        for tag, reply in enumerate(edges, 1):
            sites = [r["rva"] for r in reply["lines"] if r["text"] == "indirect-jump"]
            assert sites == ([0x1031] if tag in tags else []), (tags, tag, reply)
        if 0 in tags:
            assert "selector range unproven" in cases["scope"], cases
        else:
            dense = tags == set(range(1, max(tags)+1)) and len(tags) > 1
            assert cases["scope"].startswith("switch;") == dense, cases
            assert "other paths unresolved" not in cases["scope"], cases
            assert [row["text"] for row in cases["lines"]] == [f"[{i-1}]" for i in sorted(tags)], cases

    # The exit is equality, not an unsigned range check. Reprocess
    # every back edge. Incrementing by two skips the odd sentinel.
    for limit, step, escape in ((11, 1, False), (39, 1, False), (19, 2, False), (19, 1, True)):
        data = fixture()
        emit(data, 0, f"45 31 e4 eb 0b 41 83 c4 {step:02x} 41 83 fc {limit:02x} 74 69 90")
        emit(data, 0x10, "44 0f a3 e2 73 ef 44 89 e1 4c 8d 05 e0 0f 00 00 49 63 0c 88 4c 01 c1 ff e1")
        emit(data, 0x40, "45 8b 21 eb c0" if escape else "eb c3")
        emit(data, 0x50, "e8 5b000000 eb ae")
        emit(data, 0x78, "c3")
        emit(data, 0xb0, "8b c1 c3")
        struct.pack_into(f"<{limit}i", data, 0x400, *[0x1040-0x2000]*(limit-1), 0x1050-0x2000)
        check(data, step == 1 and not escape)


def byte_roots(exe, root):
    # An enum may use a byte but have only a few local labels. These
    # anchors admit exact call queries without guessing a switch bound.
    path = root / "enum.exe"

    def check(index="0f b6 01", suffix="", kind="ordinary", valid=False):
        data = fixture()
        code = bytes.fromhex(index)
        code += bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1000-len(code)-7)
        code += bytes.fromhex("48 63 04 82 48 01 d0 " + suffix + " ff e0")
        data[0x200:0x200+len(code)] = code
        emit(data, len(code), "b8 05 00 00 00 c3")
        emit(data, 0x40, "e8 4b 00 00 00 c3")
        emit(data, 0x60, "e8 2b 00 00 00 c3")
        emit(data, 0x90, "c3")
        first = 0x1000+len(code)
        jump = first-2
        slots = [0x1040, first, 0x1040]
        if kind in ("back", "off-by-one"):
            slots[2] = 0x1050
            emit(data, 0x3e, "31 d2")
            emit(data, 0x50, "75 ee c3" if kind == "back" else "75 ef c3")
        elif kind == "gap":
            slots.extend([0, 0x1060])
        elif kind == "middle":
            slots.append(first+1)
        elif kind == "earlier":
            slots.append(0x1001)
        elif kind == "no_start":
            slots = [0x1040, 0x1060]
        elif kind == "foreign":
            slots.append(0x1090)
        elif kind == "writable":
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        struct.pack_into(f"<{len(slots)}i", data, 0x400, *(ip-0x2000 for ip in slots))
        path.write_bytes(data)
        queries = ("xref call:1090 32\nexplain call:1040 1\nasm func:entry 64\n"
                   f"xref 1040 32\nexplain {jump:x}[*] 8\nexplain call:1040 1\nxref call:1090 32\n")
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=queries.encode(),
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, answer, listing, edges, cases, repeat, again = map(json.loads, result.splitlines())
        assert refs == again and answer == repeat
        assert [r["rva"] for r in refs["lines"]] == ([0x1040] if valid else []), (index, kind, refs)
        assert bool(answer.get("lines")) == valid, (index, kind, answer)
        assert not any(r["text"] == "indirect-jump" for r in edges["lines"]), edges
        if valid:
            assert refs["coverage"] == "partial" and "partial" in listing["scope"], listing
            ips = {r["rva"] for r in listing["lines"]}
            assert first in ips and 0x1040 in ips and not ips.intersection((0x1060, 0x1090)), listing
            assert [r["rva"] for r in cases["lines"]] == slots[:3], cases
            assert "selector range unproven" in cases["scope"], cases

    check(valid=True)
    check(kind="foreign", valid=True)
    check(kind="back", valid=True)
    check(kind="off-by-one")
    check(suffix="48 8d 79 20", valid=True)
    check(index="0f b6 c1 83 c0 fe", valid=True)
    check(index="0f b6 c2 8d 40 f0", valid=True)
    check(index="0f b6 01 83 e8 02", valid=True)
    for kind in ("gap", "middle", "earlier", "writable", "no_start"):
        check(kind=kind)
    for index in ("0f b7 01", "0f b6 01 b0 01", "0f b6 01 89 d0", "b9 01000000 0f b6 c1",
                  "31 c9 ff c1 0f b6 c1", "0f b6 01 83 c0 02"):
        check(index=index)


def spilled_labels(exe, root):
    path = root / "spilled-labels.exe"

    def check(*, define="44 89 e3", update="", zero=0x1060, good=True, mutable=False):
        data = fixture()
        # A dword copy is saved as a qword across a possible alias.
        # BSR separates the reload from the dispatch's local window.
        head = bytes.fromhex("48 83 ec 38 41 89 cc " + define + " 48 89 5c 24 20")
        head += bytes.fromhex("48 8d 4c 24 30 e8") + struct.pack("<i", 0x90-len(head)-10)
        head += bytes.fromhex(update + " 4c 8b 6c 24 20 41 0f bd fc 41 83 fc 02 77")
        head += bytes([0x60-len(head)-1])
        head += bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1000-len(head)-7)
        head += bytes.fromhex("4a 63 04 aa 48 01 d0 ff e0")
        data[0x200:0x200+len(head)] = head
        emit(data, 0x50, "e8 4b 00 00 00 48 83 c4 38 c3")
        emit(data, 0x60, "48 83 c4 38 c3")
        emit(data, 0x70, "31 c0 48 83 c4 38 c3")
        emit(data, 0x90, "c6 01 00 c3")
        emit(data, 0xa0, "c3")
        struct.pack_into("<3i", data, 0x400, zero-0x2000, -0xfb0, -0xf90)
        if mutable:
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        path.write_bytes(data)
        commands = b"xref call:10a0 4\nasm func:entry 80\nxref 1050 4\n"
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands,
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, listing, edges = map(json.loads, raw.splitlines())
        assert [x["rva"] for x in refs["lines"]] == ([0x1050] if good else []), refs
        assert (0x1050 in [x["rva"] for x in listing["lines"]]) == good, listing
        assert "partial" in listing["scope"] and not edges["lines"], (listing, edges)

    check()
    check(define="44 89 d3", good=False)
    check(update="89 54 24 20", good=False)
    check(update="c6 44 24 27 00", good=False)
    check(update="41 ff c4", good=False)
    check(zero=0x1070, good=False)
    check(mutable=True, good=False)


def split_bases(exe, root):
    # A conditional path may initialize a table base that another path
    # lacks. When both initialize it, the two bounds can also differ.
    path = root / "split-bases.exe"

    def check(alternate, pointer=False, *, narrow=False, broken=False, retry=False):
        data = fixture()
        emit(data, 0, "85 c9 74 0c")
        if alternate == "unknown":
            emit(data, 4, "eb 11")  # enter the guard without assigning R8
        else:
            table = 0x2000 if alternate == "same" else 0x2020
            emit(data, 4, "4c 8d 05 " + struct.pack("<i", table-0x100b).hex() + " eb 0a")
        emit(data, 0x10, "4c 8d 05 e9 0f 00 00 48 83 fa 02 76 03 c3")
        if narrow:
            # Base A can use just rows 0 and 1. Base B can use all three.
            emit(data, 0xb, "eb 1f")
            emit(data, 0x17, "48 83 fa 01 76 03 c3")
            emit(data, 0x2c, "48 83 fa 02 76 ee c3")
        if retry:
            emit(data, 0x40, "48 89 ca eb db")  # overwrite RDX and bypass the guard
        else:
            emit(data, 0x40, "c3")
        jump = 0x1020 if pointer else 0x1027
        emit(data, 0x20, "41 ff 24 d0" if pointer else "49 63 0c 90 4c 01 c1 ff e1")
        for at in (0x48, 0x60, 0x68, 0xb0):
            emit(data, at, "c3")
        emit(data, 0x50, "e8 5b000000 c3")
        emit(data, 0x70, "e8 3b000000 c3")
        for offset in (0, 32):
            rows = [0x1040+offset, 0x1048+offset, 0x1050+offset]
            if broken and offset:
                rows[-1] = 0x3000
            if pointer:
                struct.pack_into("<3Q", data, 0x400+offset, *(0x140000000+ip for ip in rows))
            else:
                struct.pack_into("<3i", data, 0x400+offset, *(ip-0x2000-offset for ip in rows))
        path.write_bytes(data)
        commands = (f"xref call:10b0 16\nexplain {jump:x}[*] 16\nexplain {jump:x}[0] 3\n"
                    "asm func:entry 64\nxref 1050 16\n"
                    f"explain {jump:x}[3] 1\n")
        output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(),
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, cases, zero, listing, edges, past = map(json.loads, output.splitlines())
        calls = [r["rva"] for r in refs["lines"]]
        if retry or broken:
            assert not calls and not edges["lines"], (calls, edges)
        elif alternate == "unknown":
            assert calls == [0x1050] and not edges["lines"], (refs, edges)
            assert "partial" in listing["scope"] and "conditional" in cases["scope"], (listing, cases)
            assert "outside known slots 0..2" in past.get("error", ""), past
        elif alternate == "same":
            assert calls == [0x1050] and "error" not in zero, (refs, zero)
            assert "outside 0..2" in past.get("error", ""), past
        else:
            assert calls == ([0x1070] if narrow else [0x1050, 0x1070]), refs
            assert zero.get("error") == "case 0 has multiple targets (+0x1040, +0x1060)", zero
            expected = [(f"[{i}]", 0x1040+8*i+shift) for i in range(3) for shift in (0, 32)
                        if i < 2 or shift or not narrow]
            assert [(v["text"], v["rva"]) for v in cases["lines"]] == expected, cases
            assert bool(edges["lines"]) != narrow, edges

    check("unknown")
    check("unknown", retry=True)
    check("same")
    commands = b"explain entry[0] 2\n"
    plain = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"], input=commands,
        env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
    assert json.loads(plain).get("error") == "no switch table recovered at +0x1000", plain
    for pointer in (False, True):
        check("different", pointer)
        check("different", pointer, narrow=True)
        check("different", pointer, broken=True)


def literal_rows(exe, root):
    # Compute the same row in different registers and widths. An index
    # may be constant on just one path, or just the first iteration.
    path = root / "literal-rows.exe"

    def check(expr, rows, pointer, *, guard=False, loop=False, mutable=False):
        data = fixture()
        code = bytes.fromhex(expr)
        if guard:
            code += bytes.fromhex("83 f8 03 77") + bytes([0x38 - len(code) - 5])
            emit(data, 0x38, "c3")
        code += bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1000 - len(code) - 7)
        code += bytes.fromhex("ff 24 c2" if pointer else "48 63 04 82 48 01 d0 ff e0")
        data[0x200:0x200+len(code)] = code
        jump = 0x1000 + len(code) - (3 if pointer else 2)
        slots = [0x1040, 0x1048, 0x1050, 0x1058]
        for ip in slots:
            emit(data, ip-0x1000, "e8 " + struct.pack("<i", 0x10b0-ip-5).hex() + " c3")
        if loop:
            # Row k dispatches row k+1. Only the last calls the helper.
            for n, ip in enumerate(slots[:-1]):
                emit(data, ip-0x1000, f"b8 {n+1:02x}000000 eb {0x1102-ip-7:02x}")
        emit(data, 0xb0, "c3")
        if mutable:
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        if pointer:
            struct.pack_into("<4Q", data, 0x400, *(0x140000000+ip for ip in slots))
        else:
            struct.pack_into("<4i", data, 0x400, *(ip-0x2000 for ip in slots))
        path.write_bytes(data)
        cmds = f"xref call:10b0 12\nasm func:entry 80\nexplain {jump:x}[*] 8\nxref call:10b0 12\n"
        output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmds.encode(),
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, body, cases, repeat = map(json.loads, output.splitlines())
        selected = [slots[n] for n in rows]
        assert refs == repeat
        assert [r["rva"] for r in refs["lines"]] == (selected[-1:] if loop else selected), (expr, pointer, refs)
        assert [r["rva"] for r in body["lines"] if r["rva"] in slots] == selected, (expr, pointer, body)
        if selected:
            assert [r["rva"] for r in cases["lines"]] == selected, (expr, pointer, cases)
        else:
            assert "error" in cases or "selector range unproven" in cases["scope"], (expr, pointer, cases)

    for pointer in (False, True):
        for expr in ("b8 03000000 ff c8 f3 aa", "b8 04000000 83 e0 0f 83 e8 02",
                     "b9 04000000 8d 41 fe", "b8 feffffff f7 d8", "b8 fdffffff f7 d0",
                     "31 c0 b0 02", "31 c0 b4 02 0f b6 c4", "b8 05000000 d1 e8",
                     "b9 01000000 6b c1 02", "6a 02 58", "b8 27000000 83 f0 25"):
            check(expr, [2], pointer)
            check(expr, [2], pointer, guard=True)
        for expr in ("b0 02", "6a 02 89 0c 24 58", "6a 02 48 83 c4 08 58",
                     "b8 02000000 ac", "b8 02000000 f7 e9", "31 c0 b4 02"):
            check(expr, [], pointer)
        check("b8 02000000", [], pointer, mutable=True)
        check("31 c0 84 c9 74 05 b8 02000000", [0, 2], pointer)
        check("85 c9 75 07 b8 01000000 eb 05 b8 03000000", [1, 3], pointer)
        check("85 c9 75 07 b8 01000000 eb 03 6a 03 58", [1, 3], pointer)
        check("85 c9 75 07 b8 01000000 eb 07 b8 06000000 d1 e8", [1, 3], pointer)
        check("31 c0", [0, 1, 2, 3], pointer, guard=True, loop=True)


def relative_inputs(exe, root):
    # Local labels in a read-only table are independently decodable.
    # A partial selector must not produce unconditional jump xrefs.
    path = root / "selector.exe"

    def check(index="89 c8", end="ff e0", *, arm=None, split=False, hoisted=False, fixed=False, valid=True):
        data = fixture()
        if hoisted:
            # A nonvolatile register holds the base across a direct call.
            head = bytes.fromhex("4c 8d 35 f9 0f 00 00 31 c0 e8 a2 00 00 00 " + index)
            head += bytes.fromhex("49 63 04 86 4c 01 f0")
            emit(data, 0xb0, "0f b6 01 c3")
        else:
            head = bytes.fromhex(index)
            head += bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1000-len(head)-7)
            head += bytes.fromhex("48 63 04 82 48 01 d0")
        code = head + bytes.fromhex(end)
        data[0x200:0x200+len(code)] = code
        first = 0x1000+len(code)
        jump = first-(4 if end.endswith("ff 64 24 20") else 2)
        slots = [first, 0x1030, arm if arm is not None else 0x1040]
        struct.pack_into("<3i", data, 0x400, *(ip-0x2000 for ip in slots))
        emit(data, len(code), "31 c0 c3")
        emit(data, 0x30, "e8 5b 00 00 00 c3")
        emit(data, 0x40, "c3")
        emit(data, 0x90, "c3")
        if split == "default":
            # No fall-through label. The second table's first entry is
            # the cold default reached by its own guard.
            emit(data, 0x40, "83 f9 02 77 23 48 8d 1d c0 0f 00 00 48 63 0c 83 48 01 d9 ff e1")
            struct.pack_into("<3i", data, 0x40c, *(ip-0x200c for ip in (0x1068, 0x1070, 0x1078)))
            for pos in (0x68, 0x70, 0x78):
                emit(data, pos, "c3")
        elif split:
            # An adjacent table uses a different RIP base. Its entries
            # would also point inside this function with the wrong base.
            emit(data, 0x40, "48 8d 1d c5 0f 00 00 48 63 0c 83 48 01 d9 ff e1")
            struct.pack_into("<3i", data, 0x40c, *(ip-0x200c for ip in (0x1050, 0x1060, 0x1070)))
            for pos in (0x50, 0x60, 0x70):
                emit(data, pos, "c3")
        path.write_bytes(data)
        queries = (f"xref call:1090 4\nexplain call:1030 1\nasm func:entry 128\n"
                   f"xref 1030 4\nexplain {jump:x}[*] 10\n")
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=queries.encode(),
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        refs, answer, listing, edges, cases = map(json.loads, raw.splitlines())
        assert [r["rva"] for r in refs["lines"]] == ([0x1030] if valid else []), (index, end, refs)
        assert bool(answer.get("lines")) == valid, (index, end, answer)
        assert not any(r["text"] == "indirect-jump" for r in edges["lines"]), edges
        if valid:
            assert refs["coverage"] == "partial" and "partial" in listing["scope"], listing
            assert 0x1030 in (r["rva"] for r in listing["lines"])
        if fixed:
            assert any(r["rva"] == jump and "-> +0x1040" in r["text"] for r in listing["lines"]), listing
        if split:
            assert [r["rva"] for r in cases["lines"]] == slots, cases
            assert "selector range unproven" in cases["scope"], cases

    # The unsigned tag is checked before subtracting its first value
    # modulo the input width. A matching run gives labels, no jump proof.
    check("80 f9 f2 77 16 8d 41 10 0f b6 c0")
    check("66 81 f9 f2 ff 77 16 8d 41 10 0f b7 c0")
    check("80 f9 f3 73 16 8d 41 10 0f b6 c0")
    check("80 f9 f2 77 16 80 c1 10 0f b6 c1")
    check("80 f9 f2 77 16 80 e9 f0 0f b6 c1")
    for index in ("80 f9 f1 77 16 8d 41 10 0f b6 c0",  # mismatched length
                  "80 f9 f2 77 16 8d 42 10 0f b6 c0",  # different input
                  "80 f9 f2 77 16 8d 41 10 0f b6 c4",  # high byte
                  "80 f9 f2 77 18 89 d1 8d 41 10 0f b6 c0"):
        check(index, valid=False)

    check()
    check(split=True)
    check(split="default")
    check("89 c9 89 c8")
    check("83 c0 e7")
    check("83 e8 05")
    check("b8 08000000 83 e8 05", valid=False)
    check("31 c0 83 c0 e7", valid=False)

    # Fresh dword fields are variable sources. They still only give
    # decoding roots, including when a branch precedes the load.
    check("8b 01")
    check("85 d2 74 3c 41 8b 06 4d 8b 66 10")
    check("8b 41 10", split=True)
    check("8b 01", arm=0x1031, valid=False)
    check("8b 01", arm=0x1030, valid=False)
    for index in ("8b 01 b0 01", "8b 01 83 e8 01", "8b 01 85 c0 74 3a",
                  "67 8b 01", "64 8b 01", "8b 04 91", "8b 44 24 30",
                  "8b 05 7a 0f 00 00", "48 8b 01"):
        check(index, valid=False)

    check("8b 44 24 30 83 e8 05 48 89 44 24 20")
    # An intervening string operation can write the counter or the
    # destination implicitly. Only a surviving variable index qualifies.
    check("89 c8 ff c8 f3 aa")
    check("b8 03000000 ff c8 f3 aa", fixed=True, valid=False)
    check("89 c8 ff c8 f3 ac", valid=False)
    check("89 c8 ff c8 48 99")
    check("89 c8 83 e0 0f 83 e8 02")
    check("89 c8 83 e0 03 83 e8 02", valid=False)
    check("89 c8 83 e0 0d 83 e8 02", valid=False)
    check("b8 04000000 83 e0 0f 83 e8 02", fixed=True, valid=False)
    check("48 8b 4c 24 30 8d 41 fc 48 89 44 24 28")
    check("48 8b 4c 24 30 8d 41 fc 48 89 4c 24 28", valid=False)
    check("48 8b 44 24 30 83 f8 02 77 63")
    check("48 8b 44 24 30 83 f8 03 77 63", valid=False)
    check("48 8b 44 24 30 83 f9 02 77 63", valid=False)
    check(end="48 89 44 24 20 48 8d 59 08 48 ff c3 89 f2 ff 64 24 20")
    check(end="48 89 44 24 20 48 8d 61 08 ff 64 24 20", valid=False)

    check(end="48 89 44 24 20 89 54 24 1c ff 64 24 20")
    check(end="48 89 44 24 20 89 54 24 1d ff 64 24 20", valid=False)
    check(end="48 89 44 24 20 89 11 ff 64 24 20", valid=False)
    check("89 c0", hoisted=True)
    check("49 89 ce 89 c0", hoisted=True, valid=False)
    for updates in ("31 c9 ff c1 ff c1", "b9 03000000 ff c9", "31 c9 ff c9 83 c1 03"):
        check(updates+" 89 c8", fixed=True, valid=False)
    check("31 c9 ff c1 ff c9 89 c8", valid=False)
    check("b9 00000000 89 c8", valid=False)
    check(arm=0x1031, valid=False)
    check(arm=0x1030, valid=False)
    check("83 7c 24 28 02 41 88 09 77 75 8b 44 24 28")
    check("83 7c 24 28 03 41 88 09 77 75 8b 44 24 28", valid=False)
    check("83 7c 24 28 02 88 4c 24 29 77 74 8b 44 24 28", valid=False)


def check_reentry(exe, root, data, site, labels, valid):
    path = root / "entry-copy.exe"
    path.write_bytes(data)
    commands = f"explain entry 100\nexplain {site:x}[*] 20\nxref 1050\nxref 1058\n"
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(),
                                  env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
    view, table, refs, extra = map(json.loads, out.splitlines())
    assert ("unresolved indirect jump" in view["scope"]) != valid, (site, view)
    assert table["scope"].startswith("switch;") == valid, (site, table)
    if valid:
        assert [v["rva"] for v in table["lines"]]==labels, table
        assert any(v["rva"]==site and v["text"]=="indirect-jump" for v in refs["lines"]), refs
    assert not extra["lines"], extra


def alternate_copies(exe, root):
    # Both guards can lead to the same copy. Its source, destination,
    # width and subsequent table base must be checked at the shared read.
    for cmp, copy in (("f9", "89 c8"), ("f8", "48 98"), ("f8", "48 63 c0"),
                      ("f9", "48 63 c1"), ("f8", "89 c0")):
        for change in ("same", "smaller", "constant", "larger", "wrong", "skip", "base", "negative"):
            data = fixture()
            emit(data, 0, "89 c8 85 d2 74 2a 83 "+cmp+" 02 77 55 "+copy)
            base = 0xb+len(bytes.fromhex(copy))
            disp = struct.pack("<i", 0x1000-base-7).hex()
            emit(data, base, "4c 8d 05 "+disp+" 49 63 04 80 4c 01 c0 ff e0")
            site = 0x1000+base+14
            to = {"skip": base, "base": base+7}.get(change, 0xb)
            operand = "fe" if change=="wrong" else cmp
            limit = {"larger": 3, "smaller": 1}.get(change, 2)
            if change=="constant":
                emit(data, 0x30, "31 c0 31 c9 eb d5")
            elif change=="negative":
                emit(data, 0x30, "b8 ff ff ff ff 89 c1 eb d2")
            else:
                emit(data, 0x30, f"83 {operand} {limit:02x} 76 {(to-0x35)&255:02x} c3")
            for addr in (0x40, 0x48, 0x50, 0x58, 0x60):
                emit(data, addr, f"b8 {addr:02x} 00 00 00 c3")
            labels = [0x1040, 0x1048, 0x1050]
            struct.pack_into("<iiii", data, 0x400, *(v-0x2000 for v in labels+[0x1058]))
            valid = change in ("same", "smaller", "constant")
            check_reentry(exe, root, data, site, labels, valid)


def rva_origins(exe, root):
    template = fixture()
    for addr in (0x48, 0x50, 0x58, 0x60):
        emit(template, addr, f"b8 {addr:02x} 00 00 00 c3")
    struct.pack_into("<IIII", template, 0x440, 0x1030, 0x1048, 0x1050, 0x1058)
    # ECX replaces its own table base. RAX is independently reloaded
    # for ADD and can also restore RCX for a second iteration.
    for reset, dest, valid in (
        ("48 8d 0d c6 ef ff ff", 7, True),
        ("48 89 c1 90 90 90 90", 7, True),
        ("48 8d 0d ca ef ff ff", 7, False),
        ("48 89 d1 90 90 90 90", 7, False),
        ("90 90 90 90 90 90 90", 7, False),
        ("48 8d 0d c6 ef ff ff", 0xd, False),
        ("48 8d 0d c6 ef ff ff", 0x10, False),
    ):
        data = template.copy()
        emit(data, 0, "48 8d 0d f9 ef ff ff 41 83 f9 02 77 53 49 63 c1")
        emit(data, 0x10, "8b 8c 81 40 20 00 00 48 8d 05 e2 ef ff ff 48 01 c1 ff e1")
        emit(data, 0x30, "41 ff c1 "+reset+f" eb {(dest-0x3c)&255:02x}")
        check_reentry(exe, root, data, 0x1021, [0x1030, 0x1048, 0x1050], valid)

    # A second comparison of R15D branches to CDQE. A bounded EAX
    # alone, including a different literal, does not prove the alias.
    for change in ("same", "other", "unknown", "late", "wider", "literal", "different", "skip", "stale"):
        data = template.copy()
        emit(data, 0, "44 89 f8 41 83 ff 02 77 57 4c 8d 05 f0 ef ff ff")
        emit(data, 0x10, "48 98 41 0f b6 84 00 50 20 00 00 41 8b 8c 80 40 20 00 00 4c 01 c1 ff e1")
        emit(data, 0x30, "41 ff c7 4c 8d 05 c6 ef ff ff 44 89 f8 41 83 ff 02 76 cd c3")
        data[0x450:0x453] = bytes((0, 2, 1))
        if change=="other":
            data[0x236] += 4
        elif change=="unknown":
            emit(data, 0x33, "49 89 c8 90 90 90 90")
        elif change=="late":
            data[0x242] += 2
        elif change=="wider":
            data[0x240] = 3
        elif change=="literal":
            emit(data, 0x3a, "31 c0 90")
        elif change=="different":
            emit(data, 0x3a, "44 89 f0")
        elif change=="skip":
            data[0x242] += 11
        elif change=="stale":
            emit(data, 0x3a, "90 90 90")
        check_reentry(exe, root, data, 0x1026, [0x1030, 0x1050, 0x1048], change=="same")


def run(exe, root):
    rva_origins(exe, root)
    alternate_copies(exe, root)
    byte_roots(exe, root)
    split_bases(exe, root)
    spilled_labels(exe, root)
    literal_rows(exe, root)
    relative_inputs(exe, root)
    separated_cases(exe, root)
    restored_tables(exe, root)
    guard_tables(exe, root)
    filtered_index(exe, root)
    paired_selectors(exe, root)
    local_spills(exe, root)
    guarded_tables(exe, root)
    sibling_tables(exe, root)
    joint_dispatches(exe, root)
    counter_entry(exe, root)
    selector_calls(exe, root)
    pointer_prefixes(exe, root)
    local_case_calls(exe, root)
    copied_selector(exe, root)
    narrow_copies(exe, root)
    guarded_nonzero_selector(exe, root)
    frame_guarded_selector(exe, root)
    retry_default(exe, root)
    rva_retry(exe, root)
    hoisted_rva_retry(exe, root)
    nested_retry(exe, root)
    copied_siblings(exe, root)
    path = root / "loops.exe"

    def check(data, valid=True, interrupt=False, padded=False):
        path.write_bytes(data)
        result = subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 128\nexplain entry 128\nexplain detail=full entry 128\ncalls entry 128\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        listing, explain, body, calls = map(json.loads, result.splitlines())
        for view in (listing, explain, body, calls):
            scope = view["scope"]
            assert ("alternate entry" in scope) != valid, view
            assert ("interrupt transfer" in scope) == interrupt, view
            if padded:
                assert "extent ends at fall-through" in scope, view
            elif valid and not interrupt:
                assert "partial" not in scope, view
        if valid:
            for view in (explain, body):
                assert "switch (" in str(view["lines"]), view
        return {line["rva"] for line in listing["lines"]}

    # Keep trap coverage visible. Only the end of the known extent
    # permits ordinary display folding on the line before a breakpoint.
    for tail, folded in (("cc", True), ("cc 90 c3", False)):
        path.write_bytes(program([bytes.fromhex("48 8b 02 48 89 44 24 20 "+tail)])[0])
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"explain entry 64\nexplain detail=full entry 64\nasm func:entry 64\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        brief, detail, listing = map(json.loads, result.splitlines())
        assert ("[rsp+32]=rax=[rdx]" in str(brief["lines"])) == folded, brief
        for answer in (brief, detail, listing):
            assert "interrupt transfer" in answer["scope"] and "int3" in str(answer["lines"]), answer
        assert [line["rva"] for line in listing["lines"]] == [0x1000, 0x1003, 0x1008]

    # A full dispatch proof does not imply that the computation is dead.
    # Protect aliases, implicit flag inputs and results at any case exit.
    setup = ("rcx=u32(ecx)", "r8=image+0x2000", "rax=i32([r8+rcx*4])", "add rax, r8")
    # The first live register determines how much of the setup survives.
    # A read of the selector or base does not require the computed target.
    for end, keep in (("b8 04 00 00 00 c3", 0), ("4c 89 c0 c3", 2),
                      ("0f 92 c2 b8 04 00 00 00 c3", 4), ("8b 00 c3", 4),
                      ("c3", 4), ("89 c8 c3", 1), ("31 c0 d3 e0 c3", 1)):
        data = fixture()
        emit(data, 0, "83 f9 01 77 3b 89 c9 4c 8d 05 f2 0f 00 00 49 63 04 88 4c 01 c0 ff e0")
        emit(data, 0x20, "b8 03 00 00 00 c3")
        emit(data, 0x30, end)
        emit(data, 0x40, "31 c0 c3")
        struct.pack_into("<ii", data, 0x400, 0x1020-0x2000, 0x1030-0x2000)
        path.write_bytes(data)
        result = subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"explain detail=full entry 64\nexplain entry 64\nasm func:entry 64\nexplain detail=full entry 64\nexplain entry 64\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        full, brief, listing, full2, brief2 = map(json.loads, result.splitlines())
        assert full == full2 and brief == brief2
        assert "add rax, r8" in str(listing["lines"]) and "image+0x2000" in str(full["lines"])
        text = brief["lines"][0]["text"]
        assert "switch (ecx at +0x1000)" in text and "default:+0x1040" in text, brief
        prefix = text.split("switch (")[0].splitlines()
        assert [line for line in prefix if line in setup] == list(setup[:keep]), (end, brief)
        assert ("image+0x2000" in text) == (keep >= 2), (end, brief)
        assert ("add rax, r8" in text) == (keep == 4), (end, brief)

    # A and B each load a table address once. B can loop locally or
    # return to A at its guard, while A also loops at its MOVZX.
    shared = fixture()
    emit(shared, 0x00, "4c 8d 05 f9 0f 00 00 0f b6 02 3c 01 77 71 "
                       "0f b6 c0 49 63 04 80 4c 01 c0 ff e0")
    emit(shared, 0x30, "48 ff c2 eb d2")
    emit(shared, 0x40, "4c 8d 0d d9 0f 00 00 0f b6 02 3c 01 77 31 "
                       "0f b6 c0 49 63 04 81 4c 01 c8 ff e0")
    emit(shared, 0x60, "48 ff c2 eb a5")
    emit(shared, 0x70, "48 ff c2 eb d2")
    struct.pack_into("<ii", shared, 0x400, 0x1030 - 0x2000, 0x1040 - 0x2000)
    struct.pack_into("<ii", shared, 0x420, 0x1060 - 0x2020, 0x1070 - 0x2020)
    assert {0x1018, 0x1058, 0x1060, 0x1070} <= check(shared)
    for at, code in ((0x60, "45 31 c0"), (0x70, "45 31 c9"), (0x64, "a9"), (0x74, "d9")):
        damaged = shared.copy()
        emit(damaged, at, code)
        check(damaged, valid=False)

    # Keep the open boundary visible while proving both table loops.
    # The final instruction, gap, adjacent runtime entry and selectors
    # all matter independently.
    padded = shared.copy()
    padded[0x27f:0x290] = b"\x90" * 17
    emit(padded, 0x90, "31 c0 c3")
    struct.pack_into("<II", padded, 0x98 + 136, 0x20e0, 24)
    struct.pack_into("<III", padded, 0x4ec, 0x1090, 0x1093, 0)
    assert {0x1018, 0x1058, 0x1060, 0x1070} <= check(padded, padded=True)
    for at, code in ((0x7f, "99"), (0x80, "eb 8c"), (0x90, "eb 7c"),
                     (0x60, "45 31 c0"), (0x74, "d9")):
        damaged = padded.copy()
        emit(damaged, at, code)
        check(damaged, valid=False, padded=True)

    # Widen a growing unrelated counter before the instruction budget
    # runs out. The new selector is read afresh on every iteration.
    counted = fixture()
    emit(counted, 0, "31 c9 4c 8d 05 f7 0f 00 00 0f b6 02 3c 01 77 6f "
                     "0f b6 c0 49 63 04 80 4c 01 c0 ff e0")
    emit(counted, 0x80, "83 c1 01")
    counted[0x283:0x2df] = b"\x90" * 92
    emit(counted, 0xdf, "e9 25 ff ff ff")
    struct.pack_into("<I", counted, 0x4e4, 0x10e4)
    struct.pack_into("<ii", counted, 0x400, 0x1080 - 0x2000, 0x107f - 0x2000)
    check(counted)
    emit(counted, 0x80, "45 31 c0")
    check(counted, valid=False)

    # Two separate comparisons may select the same LEA. The second
    # path must constrain the whole address index to the same table.
    split = fixture()
    emit(split, 0x00, "75 2e 48 83 f8 01 77 77 4c 8d 05 f1 0f 00 00 "
                      "49 63 04 80 4c 01 c0 ff e0")
    emit(split, 0x30, "48 83 f8 01 76 d2 c3")
    emit(split, 0x40, "c3")
    emit(split, 0x50, "c3")
    struct.pack_into("<ii", split, 0x400, 0x1040 - 0x2000, 0x1050 - 0x2000)
    assert {0x1040, 0x1050} <= check(split)
    for at, code in ((0x30, "90"), (0x33, "02"), (0x32, "f9"), (0x35, "dd")):
        damaged = split.copy()
        emit(damaged, at, code)
        check(damaged, valid=False)
    split[0x27f] = 0xcc
    check(split, interrupt=True)

    # A mid-function INT3 can precede a recovered case. Keep the interrupt
    # diagnostic and verify that resuming with unknown registers is safe.
    split[0x207] = 0x37  # default goes to INT3 immediately before case 0
    check(split, interrupt=True)
    split[0x207] = 0x36  # the next byte is not reachable by another path
    check(split, valid=False, interrupt=True)
    resume = shared.copy()
    resume[0x20d] = 0x21  # the known case at +0x1030 still needs R8
    check(resume, valid=False, interrupt=True)

    # An out-of-row branch to a cold trap has no normal successor.
    # A returning block without an established tail exit stays partial.
    cold = shared.copy()
    emit(cold, 0x7f, "eb 0f")
    struct.pack_into("<I", cold, 0x4e4, 0x1081)
    emit(cold, 0x90, "48 8b 02 0f 0b")
    check(cold)
    emit(cold, 0x93, "c3")
    check(cold, valid=False)
    # The terminating opcode must be reachable on every normal path,
    # including after folded byte/word loads or vector cleanup.
    narrow = cold.copy()
    emit(narrow, 0x90, "0f b7 04 25 78 00 00 00 c5 f8 77 4c 8b ca 48 8d 0a 0f 0b")
    check(narrow)
    emit(narrow, 0x9b, "74 04 90")
    check(narrow, valid=False)
    emit(narrow, 0x90, "0f b7 04 25 78 00 00 00 c3 0f 0b")
    check(narrow, valid=False)

    # A separate runtime row calls a returning helper, then optionally
    # calls it again before trapping. The helper is a distinct entry.
    cleanup = cold.copy()
    emit(cleanup, 0x90, "b9 01 00 00 00 e8 36 00 00 00 85 c0 74 05 e8 2d 00 00 00 0f 0b")
    emit(cleanup, 0xd0, "31 c0 c3")
    struct.pack_into("<II", cleanup, 0x98+136, 0x20c0, 36)
    struct.pack_into("<9I", cleanup, 0x4c0, 0x1000, 0x1081, 0, 0x1090, 0x10a5, 0,
                     0x10d0, 0x10d3, 0)
    assert not any(ip >= 0x1090 for ip in check(cleanup))
    for at, code in ((0x9d, "01"), (0x9d, "06"), (0x9d, "07"), (0x9d, "f1"),
                     (0x9e, "c3"), (0xa3, "c3"), (0x9e, "ff e0"), (0x95, "ff d0"),
                     (0x96, "37"), (0x96, "f6 ff ff ff"), (0x96, "6f ff ff ff")):
        damaged = cleanup.copy()
        emit(damaged, at, code)
        check(damaged, valid=False)
    # A cleanup loop with a branch back to the test still has one exit.
    loop = cleanup.copy()
    emit(loop, 0x9c, "74 07 e8 2d 00 00 00 eb f5 0f 0b")
    struct.pack_into("<I", loop, 0x4d0, 0x10a7)
    check(loop)
    for at, code in ((0xa4, "f6"), (0xa4, "62"), (0x9c, "eb 00"), (0xa5, "c3")):
        damaged = loop.copy()
        emit(damaged, at, code)
        check(damaged, valid=False)

    # A small separate runtime row can set constants and return to an
    # existing continuation. No facts may be imported across that edge.
    emit(cold, 0x70, "75 06 eb d3")
    emit(cold, 0x78, "c3")
    emit(cold, 0x90, "bb 01 00 00 00 eb e1")
    struct.pack_into("<I", cold, 0x98 + 140, 24)
    struct.pack_into("<III", cold, 0x4ec, 0x1090, 0x1097, 0)
    check(cold)
    copied = cold.copy()
    emit(copied, 0x90, "48 89 fe eb e3")
    check(copied)
    emit(copied, 0x90, "48 89 fc")  # MOV RSP, RDI
    check(copied, valid=False)
    # Re-entry past the guard, down a path requiring the old R8, or
    # at an unvisited address invalidates the joint proof.
    for back in (0xb7, 0xc9, 0xe0):
        damaged = cold.copy()
        damaged[0x296] = back
        check(damaged, valid=False)

    # State 0 stores 8 or 9 to the same slot via two different frame
    # registers. A direct read-only helper precedes the reload and SUB 7.
    # The merged [8,9] must yield both states 1 and 2, but never state 3.
    spills = fixture()
    emit(spills, 0x00, "55 41 56 48 83 ec 48 48 8d 6c 24 40 "
                       "4c 8d 35 ed 0f 00 00 31 c9 eb 01")
    emit(spills, 0x18, "89 c8 49 63 04 86 4c 01 f0 ff e0")
    emit(spills, 0x28, "85 d2 74 0c c7 44 24 30 08 00 00 00 eb 12")
    emit(spills, 0x38, "c7 45 f0 09 00 00 00 eb 07")
    emit(spills, 0x48, "e8 43 00 00 00 8b 4c 24 30 83 e9 07 eb c2")
    for at in (0x60, 0x68, 0x70):
        emit(spills, at, "48 83 c4 48 41 5e 5d c3")
    emit(spills, 0x90, "31 c0 c3")
    struct.pack_into("<4i", spills, 0x400, *(rva - 0x2000 for rva in (0x1028, 0x1060, 0x1068, 0x1070)))
    assert check(spills) & {0x1060, 0x1068, 0x1070} == {0x1060, 0x1068}

    def unresolved(damaged):
        path.write_bytes(damaged)
        view = json.loads(subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"], input=b"asm func:entry 128\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20))
        assert "unresolved indirect jump" in view["scope"], view

    # The unchecked fall-through calls a helper whose final direct
    # callee reaches UD2 even if its internal breakpoint resumes.
    trap = fixture()
    emit(trap, 0, "48 83 f8 01 76 05 e8 75 00 00 00 4c 8d 05 ee 0f 00 00 "
                  "49 63 04 80 4c 01 c0 ff e0")
    emit(trap, 0x40, "c3")
    emit(trap, 0x50, "c3")
    emit(trap, 0x80, "48 83 ec 28 85 c9 74 01 90 e8 12 00 00 00 cc")
    emit(trap, 0xa0, "48 83 ec 28 85 d2 74 01 cc 0f 0b cc")
    struct.pack_into("<ii", trap, 0x400, 0x1040 - 0x2000, 0x1050 - 0x2000)
    struct.pack_into("<II", trap, 0x98+136, 0x20c0, 36)
    struct.pack_into("<9I", trap, 0x4c0, 0x1000, 0x1080, 0, 0x1080, 0x108f, 0x2080,
                     0x10a0, 0x10ac, 0x2080)
    trap[0x480:0x488] = bytes.fromhex("01 04 01 00 04 42 00 00")
    assert {0x1040, 0x1050} <= check(trap)
    def exit_views(data):
        path.write_bytes(data)
        result = subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 128\nexplain entry 128\nexplain detail=full entry 128\ncalls entry 128\n",
            env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20)
        return list(map(json.loads, result.splitlines()))
    for view in exit_views(trap):
        assert str(view["lines"]).count("noreturn")==1, view
    nested = json.loads(subprocess.check_output(
        [exe, path, "--json=v1", "--session=full", "--gpu=off"], input=b"asm func:10a0 32\n",
        env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=20))
    assert "interrupt transfer" in nested["scope"], nested
    for at, code in ((0xa8, "c3"), (0xa6, "90 cc c3"), (0xa6, "ff e0"), (0xa7, "03"), (0xa7, "fe"),
                     (0xa9, "cc cc"), (0x8a, "f2 ff ff ff")):
        damaged = trap.copy()
        emit(damaged, at, code)
        unresolved(damaged)
        if at==0xa8:
            for view in exit_views(damaged):
                assert "noreturn" not in str(view["lines"]), view

    # An unregistered leaf after the caller's exact stack restoration
    # only sets volatile arguments and jumps to a separate runtime entry.
    tail = shared.copy()
    emit(tail, 0, "53 48 83 ec 20 4c 8d 05 f4 0f 00 00 0f b6 02 3c 01 77 6c "
                  "0f b6 c0 49 63 04 80 4c 01 c0 ff e0")
    emit(tail, 0x34, "d7")
    emit(tail, 0x64, "aa")
    emit(tail, 0x7f, "48 83 c4 20 5b eb 1a")
    emit(tail, 0xa0, "85 d2 74 03 45 31 c9 41 b8 01 00 00 00 eb 11")
    emit(tail, 0xc0, "c3")
    struct.pack_into("<II", tail, 0x98+136, 0x20c0, 24)
    struct.pack_into("<6I", tail, 0x4c0, 0x1000, 0x1086, 0x2080, 0x10c0, 0x10c1, 0x2090)
    tail[0x480:0x488] = bytes.fromhex("01 05 02 00 05 32 01 30")
    tail[0x490:0x494] = bytes.fromhex("01 00 00 00")
    check(tail)
    for at, code in ((0xa3, "04"), (0xa4, "45 31 e4"), (0xad, "ff e0"), (0xae, "93")):
        damaged = tail.copy()
        emit(damaged, at, code)
        check(damaged, valid=False)

    # SAVE_NONVOL and ALLOC_SMALL can share the offset at the end
    # of the prologue. The second row describes a contiguous child.
    home = tail.copy()
    emit(home, 0, "48 89 6c 24 08 53 48 83 ec 20 4c 8d 05 ef 0f 00 00 0f b6 02 3c 01 77 67 "
                  "0f b6 c0 49 63 04 80 4c 01 c0 ff e0")
    emit(home, 0x34, "dc")
    emit(home, 0x64, "af")
    emit(home, 0x7f, "48 8b 6c 24 30 48 83 c4 20 5b eb 15")
    struct.pack_into("<II", home, 0x98+136, 0x20c0, 36)
    first = (0x1000, 0x100a, 0x2080)
    struct.pack_into("<9I", home, 0x4c0, *first, 0x100a, 0x108b, 0x20a0, 0x10c0, 0x10c1, 0x2090)
    home[0x480:0x48c] = bytes.fromhex("01 0a 04 00 0a 54 06 00 0a 32 06 30")
    home[0x4a0:0x4b0] = bytes.fromhex("21 00 00 00")+struct.pack("<3I", *first)
    check(home)
    for at, value in ((0x204, 0x10), (0x205, 0x57), (0x287, 0x28), (0x288, 0x5e),
                      (0x486, 0x07), (0x489, 0x42), (0x481, 9)):
        damaged = home.copy()
        damaged[at] = value
        check(damaged, valid=False)

    # The first path through table A reaches B with RDX <= 1. A later
    # path extends that bound to 2. Read all three slots after convergence,
    # and reject the same graph when only EDX is checked on the later edge.
    delayed, _ = program([b"\xcc" * 0x1100])
    emit(delayed, 0, "83 f9 01 77 6b 89 c9 4c 8d 05 f2 01 00 00 49 63 04 88 4c 01 c0 ff e0")
    emit(delayed, 0x20, "48 83 fa 01 76 2a c3")
    emit(delayed, 0x30, "90 90 90 90 48 83 fa 02 76 16 c3")
    emit(delayed, 0x50, "4c 8d 05 e9 01 00 00 49 63 04 90 4c 01 c0 ff e0")
    for at in range(0x70, 0xc0, 0x10):
        emit(delayed, at, "c3")
    struct.pack_into("<ii", delayed, 0x400, 0x20 - 0x200, 0x30 - 0x200)
    struct.pack_into("<4i", delayed, 0x440, *(at - 0x240 for at in (0x80, 0x90, 0xa0, 0xb0)))
    assert check(delayed) & {0x1080, 0x1090, 0x10a0, 0x10b0} == {0x1080, 0x1090, 0x10a0}
    emit(delayed, 0x34, "90")
    unresolved(delayed)

    for at, code in ((0x3a, "ec"), (0x3b, "06"), (0x3f, "c6 44 24 31 00 eb 02"),
                     (0x3f, "89 02 eb 05"), (0x3f, "48 8d 4c 24 30 eb 02"),
                     (0x90, "89 44 24 38 c3"), (0x90, "89 01 c3")):
        damaged = spills.copy()
        emit(damaged, at, code)
        unresolved(damaged)
    home = spills.copy()
    home[0x22f], home[0x23a], home[0x250] = 0x10, 0xd0, 0x10
    unresolved(home)
    # Both unsigned guards are needed to establish the stored interval.
    guards = spills.copy()
    emit(guards, 0x28, "83 fa 08 72 33 83 fa 09 77 2e 89 54 24 30 eb 10")
    check(guards)
    emit(guards, 0x2b, "90 90")
    unresolved(guards)

    # A direct stack reload can itself precede MOVSXD. Discover each
    # additional state on the previous state's back edge.
    for width, store, load in ((1, "c6", "0f b6"), (2, "66 c7", "0f b7"), (4, "c7", "8b")):
        data = spills.copy()
        emit(data, 0x07, "4c 8d 35 f2 0f 00 00")
        for state, at in enumerate((0x0e, 0x28, 0x40)):
            op = bytes.fromhex(store + " 44 24 30") + state.to_bytes(width, "little")
            emit(data, at, op.hex() + " eb %02x" % ((0x18 - at - len(op) - 2) & 255))
        emit(data, 0x18, load + " 44 24 30 49 63 04 86 4c 01 f0 ff e0")
        struct.pack_into("<i", data, 0x404, 0x1040 - 0x2000)
        assert check(data) & {0x1040, 0x1068, 0x1070} == {0x1040, 0x1068}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(Path(sys.argv[1]).resolve(), Path(directory))
