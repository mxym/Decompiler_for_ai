"""Independent ELF64 LSDA ranges, nested cleanups and invalid encodings."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf_exits import closed_frames, version_hash


def pads():
    # The first call has both a normal RET and an exceptional continuation.
    # The first landing pad can itself throw, into the second landing pad.
    data = closed_frames(personality=True, caller=(
        "e8 1b000000 c3 9090 e8 33000000 c3 9090 e8 4b000000 c3"))
    data[0x240] = data[0x260] = 0xc3
    data[0x3ec:0x3f8] = bytes.fromhex("ff ff 01 08 00 05 08 00 08 05 10 00")
    return data


def split_frames(*, padding="90", args=0, cfa=32, prefix=None, malformed=False, separate=False):
    # The primary function calls a helper, then tears its frame down.
    # The associated pad lives in a second FDE. Its prologue is just
    # alignment, so the inherited CFA starts after the first NOP.
    gap = bytes.fromhex(padding)
    align = len(gap)
    if separate:
        gap += b"\xeb\xfe"  # a non-fallthrough entry before the second pad
    skip = len(gap)
    hot = bytes.fromhex("55 4883ec10 e836000000 4883c410 5d c3 eb")+bytes([14+skip])
    cold = gap+b"\xe8"+struct.pack("<i", 0x1060-0x1025-skip)+b"\xeb"+bytes([0xe3-skip])
    data = closed_frames(cold.hex(), personality=True, caller=hot.hex(),
                         imports=dict(name="__gxx_personality_v0", kind=1, indirect=True,
                                      soname="libstdc++.so.6", version="CXXABI_1.3"))
    struct.pack_into("<Q", data, 24, 0x1000)
    struct.pack_into("<i", data, 0x300+28+19, 0x32e0-0x2000-28-19)
    data[0x240] = data[0x260] = 0xc3
    off = struct.unpack_from("<i", data, 0x310)[0]
    normal = bytes.fromhex("41 0e10 8602 44 0e20 2e10 45 2e00 44 0e10 41 0e08 c6 41 0e20 8602")
    extra = bytes([0x40+align]) if prefix is None else prefix
    other = extra+bytes([0x0e, cfa, 0x86, 2, 0x2e, args])
    if malformed:
        other += bytes.fromhex("2e ff ff ff ff")
    for i, (at, code, rules) in enumerate(((0x1000, hot, normal), (0x1020, cold, other))):
        lsda = 0xc0+i*16
        raw = b"\x04"+struct.pack("<i", lsda-off-17)+rules
        raw += bytes((-len(raw)) % 4)
        struct.pack_into("<i", data, 0x310+8*i, off)
        struct.pack_into("<IIii", data, 0x300+off, 12+len(raw), off+4-28, at-0x2008-off, len(code))
        data[0x310+off:0x310+off+len(raw)] = raw
        off += 16+len(raw)
    data[0x3c0:0x3c8] = bytes.fromhex("ff ff 01 04 05 05 10 00")
    data[0x3d0:0x3d4] = bytes.fromhex("ff ff 01 00")
    return data


def self_defined(*, name="__cxa_rethrow", version="CXXABI_1.3", library="libstdc++.so.6",
                 impl="ebfe", duplicate=False, delta=0, hidden=False, bad_hash=False,
                 weak=False, slot_version=3, self_version=3, repeat_id=False, final=True):
    # The caller reaches its own runtime through a PLT slot. Symbol
    # spelling, version and an exact terminal body must all agree.
    caller = "53 e84a000000"+("" if final else " 5b c3")
    opts = dict(name=name, info=0x22 if weak else 0x12, defined=True, binding=0x1020,
                duplicate=duplicate, version_id=slot_version | (0x8000 if hidden else 0))
    data = closed_frames(impl, caller=caller, imports=opts)
    data.extend(bytes(0x200))
    struct.pack_into("<Q", data, 0x540, len(bytes.fromhex(impl))+delta)
    struct.pack_into("<QQ", data, 64+3*56+32, 0x600, 0x600)
    names = library.encode()+b"\0"+version.encode()+b"\0"
    data[0x640:0x640+len(names)] = names
    records = [(1, 1, library, 0x40), (0, self_version, version, 0x41+len(library))]
    if repeat_id:
        records.append(records[-1])
    for i, (flags, index, label, pos) in enumerate(records):
        check = version_hash(label) ^ int(i > 0 and bad_hash)
        step = 28 if i+1 < len(records) else 0
        struct.pack_into("<HHHHIIIII", data, 0x740+28*i, 1, flags, index, 1, check, 20, step, pos, 0)
    ph = 64+4*56
    length = struct.unpack_from("<Q", data, ph+32)[0]
    tags = list(struct.iter_unpack("<QQ", data[0x400:0x400+length]))[:-1]
    tags = [(tag, 0x40+len(names) if tag == 10 else value) for tag, value in tags]
    tags += [(14, 0x40), (0x6ffffffc, 0x3340), (0x6ffffffd, len(records)), (0, 0)]
    for i, tag in enumerate(tags):
        struct.pack_into("<QQ", data, 0x800+i*16, *tag)
    struct.pack_into("<IIQQQQQQ", data, ph, 2, 6, 0x800, 0x3400, 0x3400, len(tags)*16, len(tags)*16, 8)
    return data


def addresses(answer):
    return [x["rva"] for x in answer["lines"]]


def check(exe, root):
    path = root / "flow.elf"

    def query(data, *queries):
        path.write_bytes(data)
        result = subprocess.check_output(
            [exe, path, "--session", "--gpu=off", "--source-map"],
            input=("\n".join(queries) + "\n").encode(),
            timeout=30, env=dict(os.environ, DFA_CACHE=str(root / "cache")))
        answers = list(map(json.loads, result.splitlines()))
        assert len(answers) == len(queries)
        return answers

    # The next block is independently live. Removing a proven exit's
    # fall-through must not hide any instructions or require that a
    # second call to that same import be the frame's last instruction.
    for indirect in (False, True):
        call = "ff 15 d5220000" if indirect else "e8 46000000"
        jcc = "7406" if indirect else "7405"
        for opts, frame, valid in [
            ({}, {}, True), (dict(name="__assert_fail"), {}, True),
            (dict(name="__stack_chk_fail", version="GLIBC_2.4"), {}, True),
            (dict(info=0x22), {}, False), (dict(version="GLIBC_2.14"), {}, False),
            (dict(name="ordinary"), {}, False), (dict(missing=True), {}, False),
            (dict(soname="invoice.so"), {}, False), ({}, dict(writable=True), False),
            ({}, dict(personality=True), False)]:
            entry = "50 85ff "+jcc+call+" 8b4714 59 c3"
            data = closed_frames(caller=entry, imports=dict(opts, indirect=indirect), **frame)
            commands = ("function-asm 1000 20", "calls 1000", "explain 1000 32", "fields 1000")
            raw, calls, body, fields, *later = query(data, *commands, *reversed(commands))
            assert (fields, body, calls, raw) == tuple(later)
            for ans in (raw, calls, body):
                assert ("noreturn" in str(ans)) == valid, (entry, opts, frame, ans)
            assert addresses(raw)[-3:] == [0x100a+indirect, 0x100d+indirect, 0x100e+indirect], raw
        # An earlier branch may merely target the call. The branch after
        # it can run forever by itself and still have no live predecessor.
        for suffix in ("85c0 75fc 59 c3", "8b4714 59 c3"):
            body = "50 85ff 7400 "+call+" "+suffix
            data = closed_frames(caller=body, imports=dict(indirect=indirect))
            raw, calls = query(data, "function-asm 1000 20", "calls 1000")
            assert "noreturn" not in str((raw, calls)), (body, raw, calls)
            assert 0x100a+indirect in addresses(raw), raw

    # A valid plain FDE is a successful empty result. It is distinct
    # from a file with no unwind metadata or malformed LSDA.
    plain, = query(closed_frames("c3", caller="31 c0 c3"), "handlers 1001")
    assert not plain["lines"] and not plain["limited"] and "ELF" in plain["scope"], plain

    data = pads()
    page, tail, protected, outside, normal, calls, owner, side = query(
        data, "handlers entry 1", "next", "handlers pc:1000", "handlers pc:1005",
        "function-asm entry", "calls direct:entry", "handlers func:1005", "explain call:1008 1")
    assert page["limited"] and not tail["limited"] and addresses(page) == [0x1008], page
    assert addresses(tail) == [0x1010] and page["lines"] + tail["lines"] == owner["lines"], tail
    assert addresses(protected) == [0x1008] and not outside["lines"], (protected, outside)
    assert "+0x1000..+0x1005" in str(page) and "+0x1008..+0x100d" in str(tail)
    assert addresses(normal) == [0x1000, 0x1005], normal
    assert addresses(calls) == [0x1000, 0x1008, 0x1010] and "EH" in calls["scope"], calls
    assert addresses(side) == [0x1008] and side["lines"][0]["src"] == [[0x1008]], side
    # An explicit FDE start must retain the second LSDA landing edge
    # and the same qualification on its personality routine.
    for payload, commands in [("85d2 7401 90 c3", ("branch 1012", "guards 1014")),
                              ("b903000000 c3", ("origin 1015,ecx",))]:
        nested = data.copy()
        nested[0x210:0x216] = bytes.fromhex(payload)
        for command in commands:
            plain, pinned = query(nested, command, command+" 32 0 1000")
            assert plain == pinned and plain["lines"], (plain, pinned)
            assert "landing pad +0x1010" in plain["scope"] and "personality unverified" in plain["scope"], plain
    # Sharing an implementation with a landing pad must not fabricate
    # a second ordinary call. Direct navigation still has both sites.
    for dest in (0x1020, 0x1060):
        shared = data.copy()
        for at in (0x1000, 0x1008):
            struct.pack_into("<i", shared, 0x201 + at - 0x1000, dest - at - 5)
        summary, all_sites = query(shared, "calls entry", "calls direct:entry")
        times = 2 if dest == 0x1020 else 3
        assert summary["lines"][0]["text"] == f"+0x{dest:x} x{times} ({times-1} EH)", summary
        assert addresses(all_sites) == [0x1000, 0x1008, 0x1010]
    # Unknown personality, a real handler address and a null type entry.
    # A null type is a catch-all, not an invented type or a cleanup.
    typed = pads()
    typed[0x3d0:0x3df] = bytes.fromhex("ff 9b 0c 01 04 00 05 08 01 01 00 00 00 00 00")
    # Move only the FDE's PC-relative pointer. CIE size and record
    # padding are taken from the fixture instead of a hardcoded FDE offset.
    data_offset = struct.unpack_from("<i", typed, 0x310)[0] + 0x300 + 17
    struct.pack_into("<i", typed, data_offset, 0x3d0 - data_offset)
    caught, = query(typed, "handlers entry")
    assert addresses(caught) == [0x1008] and "catch (...)" in str(caught), caught
    for sample, offset, value in (
        (data, 0x3ef, 7),   # second call-site record truncated
        (data, 0x3f1, 30),  # range outside the indexed frame
        (data, 0x3f2, 23),  # pad outside the indexed frame
        (data, 0x3f4, 4),   # overlapping ranges
        (typed, 0x3d8, 9),  # action index into a suffix
        (typed, 0x3d9, 2),  # type overlaps the action list
        (typed, 0x3da, 127),  # cyclic action chain
    ):
        damaged = sample.copy()
        damaged[offset] = value
        handlers, physical = query(damaged, "handlers entry", "calls direct:entry")
        assert not handlers["lines"] and "invalid" in handlers["scope"], (offset, handlers)
        assert addresses(physical) == [0x1000], (offset, physical)

    for opts, ok in [({}, True), ({"padding": "660f1f440000"}, True),
                     ({"prefix": bytes([2, 1])}, True), ({"prefix": bytes([3, 1, 0])}, True),
                     ({"padding": "55"}, False), ({"padding": "eb00"}, False),
                     ({"prefix": b"\x42"}, False), ({"args": 8}, False),
                     ({"cfa": 40}, False), ({"malformed": True}, False)]:
        sample = split_frames(**opts)
        cold_site = 0x1020+len(bytes.fromhex(opts.get("padding", "90")))
        primary, side, both, raw, again = query(sample, "calls direct:1000 64", "handlers 1020",
                                               "calls direct:1020 64", "function-asm 1000", "calls direct:1000 64")
        assert primary == again and not side["lines"], (opts, primary, side)
        assert addresses(primary) == ([0x1005, cold_site] if ok else [0x1005]), (opts, primary)
        assert cold_site not in addresses(raw), raw
        if ok:
            assert "EH" in primary["lines"][1]["text"], primary
            assert addresses(both) == addresses(primary), both

    # A verified edge enters a second pad after a non-fallthrough
    # transfer. No warm-up query or scan past that transfer is needed.
    for opts in ({}, {"args": 8}):
        single, owner, asm, wrong, whole = query(
            split_frames(separate=True, **opts),
            "explain call:0x1023 1", "calls direct:0x1020 20", "function-asm 0x1023 4",
            "explain call:0x1024 1", "function-asm 0x1000 32")
        assert "error" in wrong and 0x1023 not in addresses(whole), (wrong, whole)
        if opts:
            assert "error" in single and 0x1023 not in addresses(owner) + addresses(asm)
            continue
        assert addresses(owner) == [0x1005, 0x1023] and "EH" in str(owner), owner
        assert addresses(single) == [0x1023] and "EH" in str(single), single
        assert single["lines"][0]["src"] == [[0x1023]] and addresses(asm)[0] == 0x1023
        result = subprocess.check_output(
            [exe, path, "--session-compact", "--json-v2", "--gpu=off", "--source-map"],
            input=b"calls direct:0x1020 20\nexplain @call:2 1\nfunction-asm @call:2 1\n",
            timeout=30, env=dict(os.environ, DFA_CACHE=str(root / "cache")))
        page, focused, raw = map(json.loads, result.splitlines())
        assert page["first_handle"] == "@call:1" and focused["lines"][0]["src"] == [["0x1023"]]
        assert "EH" in str(focused) and raw["lines"][0]["at"] == "0x1023", (focused, raw)

    # Only a strong local runtime definition with the right provider,
    # version, binding and a closed body can close a final PLT call.
    for opts, valid in [
            ({}, True), (dict(name="__cxa_throw"), True),
            (dict(name="_ZSt9terminatev", version="GLIBCXX_3.4"), True),
            (dict(impl="eb0290c3c3"), False), (dict(impl="c3"), False),
            (dict(final=False), False), (dict(version="CXXABI_1.4"), False),
            (dict(hidden=True), False), (dict(weak=True), False),
            (dict(duplicate=True), False), (dict(slot_version=2), False),
            (dict(delta=1), False), (dict(library="other.so"), False),
            (dict(repeat_id=True), False), (dict(bad_hash=True), False)]:
        asm, = query(self_defined(**opts), "function-asm 0x1000")
        assert ("noreturn" in str(asm)) == valid, (opts, asm)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
