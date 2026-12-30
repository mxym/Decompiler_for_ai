"""Physical ABI proofs on generated PE64 and ELF64 code. No fixture is executed."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_call_inputs import add_crt_import, append_unwind, direct, pe_call
from test_native_callsite import run, text
from test_native_query import program
from test_native_stack_calls import B, FIFTH, FRAME, LEAF, REGS, fork, view
from test_sys_core_abi import chain_view
from test_sys_sysv_paths import ARG7, STACK, probe


def shared_calls(exe, path, depth, last, *, back_edge=False):
    # Two functions per level. The final uses are reached along 2**depth
    # routes. Reusing a checked suffix is safe only for the same bank.
    pro, end = B("4883ec28"), B("4883c428 c3")
    frame, leaf = "01040100 04420000", "01000000"

    def call(base, body, target):
        return body + direct(0xe8, base + len(body), target)

    def block(i):
        return 0x1020 + 32*i

    root = call(0x1000, pro+B("31c9 31d2"), block(0)) + B("b807000000") + end
    parts = [root]
    for i in range(2*depth - 1):
        level = (i+1)//2
        dest = block(2*level + 1)
        left = pro + B("f7c3") + struct.pack("<I", 1 << level) + B("7407")
        body = call(block(i), left, dest) + B("eb05")
        right = dest + (16 if level == depth-1 else 32)
        parts.append(call(block(i), body, right) + end)
    terminal = block(2*depth - 1)
    entry = terminal + 32
    pc = entry + len(pro) + 2
    right = call(terminal + 16, pro, block(0)) + end if back_edge else B(last)
    parts += [B("0f57c0 31c0 c3"), right, call(entry, pro+B("ff13"), 0x1000) + end]
    data, entries = program(parts)
    assert entries[-3:] == [terminal, terminal + 16, entry]
    struct.pack_into("<I", data, 0x98+16, entry)
    append_unwind(data, [frame]*(len(parts)-3) + [leaf, frame if right.startswith(pro) else leaf, frame])
    path.write_bytes(data)
    exact = f"explain call:rva:{pc:x} 1"
    whole = "explain entry 64"
    for ordered in ([exact, whole], [whole, exact]):
        first, second, _, repeat = map(text, run(
            exe, path, [*ordered, "explain 1020 64", ordered[0]], mode="--session-compact"))
        assert first == repeat, (first, repeat)
        expected = last == "0f57c0 31c0 c3" and not back_edge
        for row in (first, second):
            assert ("sub_1000()" in row) == expected, (depth, last, back_edge, row)
            if not expected:
                assert "sub_1000(" not in row, row


def distant_owners(exe, path):
    # A zero-position C++ declaration can still have a receiver. The
    # target initializes XMM0, calls a consuming leaf, then branches and
    # prepares its own RCX before a tail transfer with the frame restored.
    # Only the distant callers have independent predecessor evidence.
    prefix = B("4883ec28 0f57c0")
    root = prefix + direct(0xe8, 0x1000+len(prefix), 0x1030)
    root += B("85c0 7402 31c0 488b0df9ffffff 4883c428")
    root += direct(0xe9, 0x1000+len(root), 0x1040)
    pad = B("c3") + b"\xcc"*0x60000
    reset, other = B("ff13"), B("ff5308")

    def check(setups, *, helper="f30f2cc0 c3", tail="8b01 c3"):
        rows = view(exe, path, root, setups, children=(B(helper), B(tail), pad),
                    target_unwind="01040100 04420000", linkage="_ZN4Pill6insertEv")
        return ["insert()" in row for row in rows]

    assert check([reset, other]) == [True, True]
    assert check([reset, fork(reset, other)]) == [True, True]
    assert not any(check([reset]))
    assert not any(check([reset, fork(other)]))
    for extra in ("4889d9", "b101", "0f57c0", "f20f100b", "c744242007000000"):
        assert not any(check([reset, other, reset+B(extra)])), extra
    for child in ("4489c0 c3", "660f7ed8 c3", "488b442428 c3", "ff13 c3"):
        assert not any(check([reset, other], helper=child)), child
    for tail in ("8b01 ff13 c3", "8b442428 c3", "8b01 ffe0"):
        assert not any(check([reset, other], tail=tail)), tail


def result_aliases(exe, path):
    # A submission after an indirect store needs two other owners
    # and proof the store address is independent of the outgoing area.
    # The terminal bank consumes R8/R9 in its first child.
    info = "01040100 04420000"
    target = B("53 4883ec30 4889cb 015104 c70101000000 48c744242000000000")
    target += direct(0xe8, 0x1000+len(target), 0x1030) + B("4531c9 4531c0 4889d9")
    target += direct(0xe8, 0x1000+len(target), 0x1050) + B("90")
    take = B("56 57 4883ec28 4c89ce 4c89c7 ff13 4801f7 4883c428 5f 5e c3")
    stop = B("4883ec28 ff15") + struct.pack("<i", 0x2160-0x105a) + B("90")
    parts = [(target, "01050200 0552 0130"), (take, "01060300 0642 0270 0160 0000"), (stop, info)]
    leaf = "01000000"

    def check(*bodies):
        before, _, end = FRAME
        # Two independent callers precede the caller under test.
        offset = 0x1060 + sum((len(code)+15)//16*16 for code, _ in bodies)
        length = len(before) + len(REGS) + 5 + len(end)
        site = offset + 2*((length+15)//16*16) + len(before)
        setup = B("488d4c2438 ff13 488d4c2420 488d5310 488d442420")
        setup += direct(0xe8, site+len(setup), 0x1060) + B("830001")
        rows = chain_view(exe, path, parts+list(bodies), [REGS, REGS, setup+REGS], provider="msvcrt.dll")
        assert "noreturn" in rows[-1], rows
        return "sub_1000(" in rows[-1]

    for body, safe in (("85d2 7404 4889d0c3 31c0c3", True),
                       ("85d2 7404 4889d0c3 4889c8c3", False),
                       ("4889d0 4885c9 480f45c1 c3", False),
                       ("4889d0 4891 c3", False),
                       ("48894c2408 488b442408 c3", False),
                       ("48894c2408 85d2 7403 31c0c3 b807000000c3", True),
                       ("66480f6ec1 66480f7ec0 c3", False),
                       ("b001 c3", False), ("ffe0", False)):
        assert check((B(body), leaf)) == safe, body

    # The frame must match at joins, including an arrival from
    # a loop where the return path may have been visited already.
    for change, safe in (("90", True), ("53", False), ("4889e5", False)):
        delta = B(change)
        branch = B("85d2 74")+bytes([len(delta)])+delta+B("4889d0c3")
        loop = B("85d2 7401 90") + delta + B("85d2 75") + bytes([252-len(delta)]) + B("4889d0c3")
        assert check((branch, leaf)) == safe, change
        assert check((loop, leaf)) == safe, change

    # Save one incoming register across a direct call. The fast
    # branch returns the saved value, the other restores the frame
    # and delegates to a direct tail. Neither path may alias RCX.
    for save, nested, result, safe in (("4889d3", "31c0", "31c0", True),
                                       ("4889cb", "31c0", "31c0", False),
                                       ("4889d3", "4889cb", "31c0", False),
                                       ("4889d3", "31c0", "4889c8", False)):
        body = B("53 4883ec20 "+save)
        body += direct(0xe8, 0x1060+len(body), 0x1090)
        body += B("85c0 7409 4889d8 4883c420 5b c3 4883c420 5b")
        body += direct(0xe9, 0x1060+len(body), 0x10a0)
        assert 32 < len(body) <= 48
        got = check((body, "01050200 0532 0130"), (B(nested+" c3"), leaf), (B(result+" c3"), leaf))
        assert got == safe, (save, nested, result)

    # A tail cycle may have an independent exit in a different
    # member. A cycle alone never proves a returning value.
    first = direct(0xe9, 0x1060, 0x1070)
    for result, safe in (("4889d0 c3", True), ("4889c8 c3", False), ("", False)):
        branch = B("85d2 7405") if result else b""
        second = branch + direct(0xe9, 0x1070+len(branch), 0x1060) + B(result)
        assert check((first, leaf), (second, leaf)) == safe, result


def consumed_cycles(exe, path):
    info = "01040100 04420000"
    head, tail = B("4883ec28"), B("4883c428 c3")
    # At this use RDX is read only on the second visit to the
    # first helper, after the other member relocated it to R8.
    setup = B("4889d9 4889fa 4989e8 4d89e1")+FIFTH
    root = head+B("488b01 490300")+b"\x90"*804+B("490301 03442450 89442420")
    after = B("03442420")+tail
    a = (0x1000+len(root)+5+len(after)+15)&~15
    root += direct(0xe8, 0x1000+len(root), a)+after
    b = a+32
    for read in ["498b00", "418b00", "31c0", "4c89c0 31c0"]:
        first = head+B("4585c9 7407")
        first += direct(0xe8, a+len(first), b)+B("eb")+bytes([len(B(read))])+B(read)+tail
        for move in ["4989d0", "4989d0 4531c0", "4989d1", "4189d0"]:
            second = head+B(move+" 31d2 4531c9")
            second += direct(0xe8, b+len(second), a)+tail
            parts = [(root, info), (first, info), (second, info)]
            row, = chain_view(exe, path, parts, [setup])
            expected = read in ("498b00", "418b00") and move == "4989d0"
            assert ("sub_1000(" in row) == expected, (read, move, row)
            if expected:
                assert "rdx=rdi" in row and "mem32[rsp+32]=7" in row, row


def disputed_lanes(exe, path):
    # An integer mask in XMM2 survives a branch in the caller. It is
    # not a scalar argument when all integer positions are consumed
    # and both direct and forwarded XMM2 reads have been excluded.
    raw = B("660f6ed0")
    active = FIFTH+REGS
    scalar = B("f30f1017")
    mirror = B("66410f6ed0")
    store = B("660f7e442420")
    cases = [active+raw, active+fork(raw), active+scalar, active+fork(raw, scalar),
             active+fork(scalar, raw), active+mirror, active+B("660f6ec0"),
             REGS+store+raw, REGS+fork(FIFTH)+raw]
    rows = view(exe, path, LEAF, cases)
    expected = [True, True, False, False, False, False, False, True, False]
    assert [("sub_1000(" in row) for row in rows] == expected, rows
    assert "xmm0.lo32" in rows[7] and ".f32" not in rows[7], rows[7]
    for prefix in ("660f7ed3", "f30f2cda", "0f28da", "ff13"):
        row, = view(exe, path, B(prefix)+LEAF, [active+raw])
        assert "sub_1000(" not in row, (prefix, row)

    body = B("4883ec28 8b442450 0301 03c2 4401c0 4401c8")
    body += direct(0xe8, 0x1000+len(body), 0x1020)+B("4883c428 c3")
    for child in ("31c0 c3", "f30f2cc2 c3", "ff13 c3"):
        row, = view(exe, path, body, [active+raw], children=(B(child),),
                    target_unwind="01040100 04420000")
        assert ("sub_1000(" in row) == (child == "31c0 c3"), (child, row)


def padded_self(exe, path):
    frame, end = B("4883ec38"), B("4883c438 c3")
    setup = FIFTH+REGS

    def inspect(*, peers=(setup, setup), group=setup, sibling=None, body=B("8b442460 0301 03c2 4401c0 4401c8"),
                fill=b"\x90", tail=b"\x90", provider="ucrtbase.dll", symbol="_assert",
                base=B("31c0"), **options):
        leave = base+end
        start = frame+body+B("85c0 75")+bytes([len(leave)])+leave+B("83f801 74")
        extra = 0 if sibling is None else len(sibling)+5
        start += bytes([len(group)+5+extra+len(end)])+group
        pc = 0x1000+len(start)
        root = start+direct(0xe8, pc, 0x1000)
        if sibling is not None:
            root += sibling
            root += direct(0xe8, 0x1000+len(root), 0x1000)
        stub = B("41b805000000 488d1530000000 488d0d35000000")
        root += end+stub
        root += b"\x90"*(-(len(root)+6+len(tail)+3)%16)
        slot = 0x1000+len(root)
        root += B("ff15")+struct.pack("<i", 0x2160-slot-6)+tail
        parts = [root]
        for other in peers:
            prefix = frame+other
            site = 0x1000+sum((len(p)+15)//16*16 for p in parts)+len(prefix)
            parts.append(prefix+direct(0xe8, site, 0x1000)+end)
        data, entries = program(parts)
        gap = entries[1]-0x1000-len(root)
        assert gap > 0
        data[0x200+len(root):0x200+len(root)+gap] = fill*gap
        append_unwind(data, ["01040100 04620000"]*len(parts))
        add_crt_import(data, provider, symbol, **options)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        exact = f"explain call:rva:{pc:x} 1"
        whole = "explain 1000 128"
        first, full, again = map(text, run(exe, path, [exact, whole, exact], mode="--session-compact"))
        assert first == again
        assert ("sub_1000(" in first) == ("sub_1000(" in full), (first, full)
        if "sub_1000(" in first:
            assert "falls through to" in full and "noreturn" not in full, full
            assert "mem32[rsp+32]=7" in first, first
            return True
        return False

    # Padding after a returning import does not close the graph. Each
    # self call needs a complete group and two separate outside owners.
    assert inspect()
    assert inspect(sibling=setup)
    assert inspect(symbol="_wassert", tail=B("6690"))
    for change in (dict(peers=(setup,)), dict(peers=(setup, REGS)),
                   dict(peers=(setup, B("c744242809000000")+setup)),
                   dict(group=FIFTH+REGS[:-6]), dict(sibling=FIFTH+REGS[:-6]),
                   dict(group=setup+B("660f6ed0")), dict(fill=b"\xcc"), dict(tail=b"\xcc"),
                   dict(provider="other.dll"), dict(delayed=True), dict(writable=True),
                   dict(body=B("8b442460 0301 03c2 4401c0")), dict(base=B("89c8")),
                   dict(base=B("8b442460")), dict(base=B("498bc1"))):
        assert not inspect(**change), change


def frame_return(exe, path):
    start, end = B("4883ec28"), B("4883c428 c3")
    info = "01040100 04420000"

    def block(at, prefix, target, suffix):
        site = at + len(start) + len(prefix)
        return start + prefix + direct(0xe8, site, target) + suffix + end

    def inspect(*, before=B("0f57c0 ff13"), after=B("4c8b4c2420 488d1424 89c3"),
                frame=B("488d4c2420"), body=B("c60101 c3"), nested=b"", observer=None,
                label=b"", predicate=None, test=B("84c0")):
        base = B("85db 75") + bytes([5 + len(end)]) + B("b801000000") + end
        root = block(0x1000, base+B("31c9 31d2"), 0x1040, B("b802000000"))
        if predicate:
            nested += B("488d4c2420")
            second = 0x1040+len(start)+len(frame)+5+len(nested)
            nested += direct(0xe8, second, 0x10c0) + test + B("7502 ff13")
        child = block(0x1040, frame, 0x1080, nested)
        pc = 0x1100 + len(start) + len(before)
        if observer:
            after += direct(0xe8, pc+5+len(after), 0x10c0)
        caller = block(0x1100, before, 0x1000, after+label)
        parts = [p.ljust(64, b"\xcc") for p in (root, child, body, observer or predicate or B("c3"))]
        data, entries = program(parts + [caller])
        assert entries == [0x1000, 0x1040, 0x1080, 0x10c0, 0x1100]
        append_unwind(data, [info, info, "01000000", "01000000", info])
        struct.pack_into("<I", data, 0x98+16, entries[-1])
        path.write_bytes(data)
        exact = f"explain call:rva:{pc:x} 1"
        whole = "explain entry 64"
        first, full, again = map(text, run(exe, path, [exact, whole, exact], mode="--session-compact"))
        assert first == again
        assert ("sub_1000()" in first) == ("sub_1000()" in full), (first, full)
        return "sub_1000()" in first

    # The leaf receives &local in RCX. The middle function never
    # reads XMM0, and the outer caller needs only the integer result.
    assert inspect()
    assert inspect(after=B("89c3"))
    # The join has lost the exact RCX value, yet a physical write
    # through entry RCX is still witnessed by the direct edge.
    assert inspect(body=B("85db 7403 48ffc1 c60101 c3"))
    for prior in ("48ffc1", "88d9", "480f45cb", "8913"):
        assert not inspect(body=B(prior+" 85db 7403 48ffc1 c60101 c3")), prior
    assert inspect(label=B("83eb01 75fb 0f57c0 0f28c8"))
    assert inspect(observer=B("0f57c0 c3"), label=B("0f28c8"))
    assert inspect(predicate=B("803900 0f95c0 c3"))
    for opts in (dict(predicate=B("803900 0f95c0 c3"), test=B("85c0")),
                 dict(predicate=B("803900 0f95c4 c3")), dict(predicate=B("803900 b001 c3")),
                 dict(nested=B("ff13")), dict(before=B("ff13 31c9")), dict(frame=B("4889d9")),
                 dict(frame=B("488d4c2410")), dict(body=B("c3")), dict(body=B("488bc1 c3")),
                 dict(body=B("4401c0 c60101 c3")), dict(body=B("660f7ec0 c60101 c3")),
                 dict(nested=B("0f28c8")), dict(label=B("0f28c8")), dict(label=B("7503 0f28c8")),
                 dict(label=B("f30f10c1 0f28c8")), dict(label=B("ff13")),
                 dict(after=B("b001 89c3")), dict(after=B("0f57c0 89c3")),
                 dict(after=B("31c0 89c3")), dict(after=B("0f45c2 89c3")),
                 dict(observer=B("660f7ec0 c3")), dict(observer=B("c3"), label=B("0f28c8"))):
        assert not inspect(**opts), opts


def index_predicate(exe, path):
    # The index has an independent address use before the conditional
    # parity test. Keep ordinary setters, mixed joins and masked data
    # whose flags were lost or overwritten as competing inputs.
    getter = B("b807000000 c3")
    seed = B("488b13 488d0413")
    masked = seed+B("83e208 740190")
    bad = [seed+B(x) for x in (
        "83e208", "83e208 720190", "83e208 85db 740190",
        "83e208 740190 b201", "83e200 740190", "83e2ff 740190", "6683e208 740190",
    )]
    cases = [masked, fork(masked), fork(masked, B("ba02000000")), fork(masked)+FIFTH,
             B("488b13 83e208 740190"), masked+B("0f57c0"), *bad]
    setups = [case + B("90")*29 for case in cases]
    rows = view(exe, path, getter, setups, after=B("4889c3"))
    assert [i for i, r in enumerate(rows) if "sub_1000()" in r] == [0, 1], rows
    for body, after in ((getter, B("31c0")), (B("8b02 c3"), B("4889c3"))):
        rows = view(exe, path, body, setups[:2], after=after)
        assert all("sub_1000()" not in r for r in rows), rows


def carried_index(exe, path):
    # A loop can prefetch a pointer before deciding to skip work.
    # One arm tests or redirects it to a distinct, proven consumer.
    # The load on the skip arm is still live at the getter after exit.
    def check(use="4885c9 74", child="488b01 c3", load="488b0b", late="",
              after="4889c3", getter="b807000000 c3", back=True):
        head = bytearray(B("85ff 7400 "+load+" 85f6 7500"))
        head[-1] = 256-len(head)
        head += B(use)
        if use.endswith("74"):
            head.append(255-len(head))
        pc = 0x1020+len(FRAME[0])+len(head)
        head += direct(0xe8, pc, 0x1010)
        head += bytes([0xeb, 254-len(head)])
        head[3] = len(head)-4
        if not back:
            head[len(B(load))+7] = len(head)-len(B(load))-8
        row, = view(exe, path, B(getter), [bytes(head)+B(late)],
                    children=[B(child)], after=B(after))
        return "sub_1000()" in row

    copy = "4889ca 4889d9"
    sink = "488b02 c3"
    assert check()
    assert check(copy, sink)
    for opts in (dict(use=""), dict(use="4885c9"), dict(use="4885c9 85db 74"),
                 dict(child="31c0 c3"), dict(child=sink), dict(after="31c0"),
                 dict(use="4889ca", child=sink), dict(use=copy), dict(back=False),
                 dict(use=copy+" b201", child=sink), dict(use=copy, child="89d0 c3"),
                 dict(load="89d9"), dict(load="b909000000"), dict(late="4889f1"),
                 dict(late="b101"), dict(late="0f57c0"), dict(late=FIFTH.hex()),
                 dict(getter="488b01 c3")):
        assert not check(**opts), opts


def joined_origins(exe, path):
    # Four unrelated disagreements precede one long shared suffix.
    # A conflicting arm at the receiver still vetoes the saved origin,
    # including when that arm is a back edge into the same test.
    arms = B("4989ca 85c07403 4d89c2 4989cb 85c07403 4d89c3 "
             "4889ce 85c07403 4c89c6 4889cf 85c07403 4c89c7")
    for edit, valid in (("", True), ("85c0 7403 4889d3", True), ("85c0 7405 4889d3 ebf7", True),
                        ("85c0 7403 4c89c3", False), ("85c0 7405 4c89c3 ebf7", False),
                        ("b301", False), ("4887fb", False)):
        prefix = B("534883ec20 4889d3")+arms+B(edit)+B("90")*220+B("4889d9")
        pc = 0x1020+len(prefix)
        body = prefix+direct(0xe8, pc, 0x1000)+B("4883c420 5bc3")
        data, entries = program([B("8b01c3"), B("31c0c3"), body])
        assert entries[-1] == 0x1020
        path.write_bytes(data)
        exact = f"explain call:rva:{pc:x} 1"
        parts = run(exe, path, [exact, "explain 1020 256", "decompile 1020 256", exact],
                    mode="--session-compact")
        assert parts[0] == parts[-1]
        assert all(("entry.rdx" in text(row)) == valid for row in parts), (edit, parts)


def outgoing_cycles(exe, path):
    # A back edge can replace a submitted dword with another complete
    # dword. It cannot preserve the old literal or repair a partial write.
    body = [FIFTH+B("85ff 7406 "+store+" ebf6")+REGS for store in
            ("89542420", "88542420", "89542424")]
    # Rejoining after a breakpoint loses old facts. A new submission
    # after verified NOP padding is independent of those facts.
    resume = B("85ff 7402 cc 90")
    body += [FIFTH+resume+REGS, resume+FIFTH+REGS, B("85ff 7402 cc 50")+FIFTH+REGS]
    rows = view(exe, path, LEAF, body)
    assert ["sub_1000(" in row for row in rows] == [True, False, True, False, True, False], rows
    assert "mem32[rsp+32]" in rows[0] and "rsp+32]=" not in rows[0], rows
    assert all("mem32[rsp+32]=7" in rows[i] for i in (2, 4)), rows


def conditional_target(exe, path):
    import json
    import subprocess
    from test_native_switch_closure import emit, fixture

    # The sum is an image address. CMOVNZ replaces every such sum.
    # A copy preserves ZF, while a later TEST, DEC or XOR replaces it.
    # A flag writer between the address calculation and the select
    # can force either arm even if the full operand is unavailable.
    cases = [
        # Copy, intervening instructions, CMOVcc, discards the sum.
        (False, "", "45", True), (True, "", "45", True), (False, "", "44", False),
        (False, "85d2", "45", False), (True, "85d2", "45", False),
        (False, "ffca", "45", False), (False, "31d2", "45", False),
        (False, "83ca01", "45", True), (True, "83ca01", "45", True),
        (True, "83ca00", "45", False), (False, "83ca01 85ff", "45", False),
        (False, "83ca80", "48", True), (True, "81caff000000", "4a", True),
        (False, "83faff", "46", True), (True, "81fa00000080", "4d", True),
        (True, "83e200", "44", True), (False, "83ca01", "44", False),
        (False, "bf01000000 09fa", "45", True),
    ]
    for copied, written, condition, replaced in cases:
        issue = copied, written, condition
        d = fixture()
        emit(d, 0, "4c8d15 f90f0000 85ff 752d eb03")
        jumps = []
        for off in (0x10, 0x38):
            code = "0fb601 83e003 4d631c82 4d01d3 "
            if copied:
                code += "4d89d9 "
            code += written+" 4d0f"+condition
            if copied:
                emit(d, off, code+"ca 41ffe1")
            else:
                emit(d, off, code+"da 41ffe3")
            jumps.append(0x1000+off+len(B(code))+1)
        targets = [0x1060+8*i for i in range(4)]
        for i, target in enumerate(targets):
            emit(d, target-0x1000, f"b8 0{i}000000 c3")
        struct.pack_into("<4i", d, 0x400, *(x-0x2000 for x in targets))
        path.write_bytes(d)
        cmds = ["xref 1060"]+[f"explain {pc:x}[*] 4" for pc in jumps]
        for step in (1, -1):
            raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                          input=("\n".join(cmds[::step])+"\n").encode())
            refs, *pages = map(json.loads, raw.splitlines()[::step])
            assert [r["rva"] for r in refs["lines"]] == ([] if replaced else jumps), (issue, refs)
            for page in pages:
                if replaced:
                    assert "no conditional mappings" in page.get("error", ""), (issue, page)
                else:
                    assert [r["rva"] for r in page["lines"]] == targets, (issue, page)


def widened_spill(exe, path):
    from test_native_switch_closure import emit, fixture

    for issue in ("", "sign", "copy", "high", "source", "short", "clobber",
                  "saved", "alias", "neighbour", "bypass", "skip_copy", "back"):
        d = fixture()
        src = {"high": "488bc1", "sign": "4863c1", "source": "8bc2", "short": "668bc1",
               "copy": "4189ca 4489d0"}.get(issue, "8bc1")
        tail = {"clobber": "ffc1", "saved": "c644241f01", "alias": "8912",
                "neighbour": "89542420"}.get(issue, "")
        setup = src+" 4889442418 "+tail
        if issue in ("bypass", "skip_copy"):
            skip = setup if issue == "bypass" else src
            setup = f"85d2 74{len(B(skip)):02x} "+setup
        guard = setup+" 83f903"
        guard += f" 77{0x70-len(B(guard))-2:02x}"
        here = len(B(guard))
        emit(d, 0, guard+" 488d05 "+struct.pack("<i", 0x1000-here-7).hex()+
             " 488b4c2418 48630c88 4801c1 4889d0 ffe1")
        targets = [0x1040+8*i for i in range(4)]
        for i, site in enumerate(targets):
            emit(d, site-0x1000, f"b8 0{i}000000 c3")
        if issue == "back":
            emit(d, 0x40, "eb c0")
        emit(d, 0x70, "31 c0 c3")
        struct.pack_into("<4i", d, 0x400, *(ip-0x2000 for ip in targets))
        path.write_bytes(d)
        a, refs, b = run(exe, path, ["explain entry 128", "xref 1040", "decompile entry 128"])
        valid = issue in ("", "sign", "copy", "neighbour")
        partial = issue in ("bypass", "skip_copy", "back")
        for answer in (a, b):
            assert ("switch (" in text(answer)) == valid, (issue, answer)
            assert ("alternate entry" in answer["scope"]) == partial, (issue, answer)
        # The original arm still reaches each label. A bypass excludes
        # a closed graph and its argument proofs, preserving local refs.
        assert bool(refs["lines"]) == (valid or partial), (issue, refs)
        assert (refs["coverage"] == "partial") == (not valid), (issue, refs)


def masked_after_address(exe, path):
    from test_native_switch_closure import emit, fixture

    # Both dispatches inherit one table address. A write after ADD
    # cannot change a computed target unless it writes the target.
    targets = [0x1060+8*i for i in range(4)]
    for issue in ("", "counter", "reuse", "index", "partial", "base", "target", "entry", "cycle", "exit"):
        d = fixture()
        emit(d, 0, "4c8d15 f90f0000 85d2 7505 eb13")
        emit(d, 0x10, "eb2e" if issue != "entry" else "4531d2 eb2b")
        jumps = []
        for off in (0x20, 0x40):
            head = "8b01 6683e003" if issue == "partial" else "0fb601 83e003"
            if issue == "index":
                head += " 31c0"
            head += " 4d631c82"
            if issue == "base":
                head += " 4531d2"
            head += " 4d01d3 "+{"counter":"41ffc0", "reuse":"4531d2", "target":"4531db"}.get(issue, "31c0")
            emit(d, off, head+" 41ffe3")
            jumps.append(0x1000+off+len(B(head)))
        for i in range(4):
            emit(d, 0x60+8*i, f"b8 0{i}000000 c3")
        if issue == "cycle":
            emit(d, 0x60, "4531d2 ebbb")
        if issue == "exit":
            emit(d, 0x60, "ffe0")
        struct.pack_into("<4i", d, 0x400, *(ip-0x2000 for ip in targets))
        path.write_bytes(d)
        a, refs, b = run(exe, path, ["explain entry 128", "xref 1060", "decompile entry 128"])
        valid = issue in ("", "counter", "reuse")
        for answer in (a,b):
            assert text(answer).count("switch (") == (2 if valid else 0), (issue, answer)
        if valid:
            assert [r["rva"] for r in refs["lines"]] == jumps, refs
            for page in run(exe, path, [f"explain {pc:x}[*] 16" for pc in jumps]):
                assert [r["rva"] for r in page["lines"]] == targets, page
        elif issue in ("target", "base", "partial"):
            assert not refs["lines"], (issue, refs)


def retried_selector(exe, path):
    from test_native_switch_closure import emit, fixture

    # A separate unsigned guard re-enters at the MOVZX. The other exit
    # restores a frame whose RBP anchor precedes the final saved register.
    data = fixture()
    emit(data, 0, "55 4889e5 56 4883ec28 4c8d0d f00f0000 85c9 783c")
    emit(data, 0x14, "0fb611 80fa03 7744 440fb6c2 4f630481 4d01c8 41ffe0")
    emit(data, 0x30, "0fb65101 80fa03 76e3 eb25")
    emit(data, 0x50, "4883c428 5e 5d e925000000")
    emit(data, 0x60, "4883c428 5e 5d c3")
    emit(data, 0x68, "31c0 ebf4")
    emit(data, 0x70, "ffc0 ebec")
    emit(data, 0x80, "31c0 c3")
    targets = [0x1030, 0x1060, 0x1068, 0x1070]
    struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in targets))
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<6I", data, 0x4e0, 0x1000, 0x1080, 0x20a0, 0x1080, 0x1083, 0x20b0)
    data[0x4a0:0x4ac] = B("01090405 0942 0560 0403 0150")
    data[0x4b0:0x4b4] = B("01000000")
    for offset, value in ((0,0), (0x4a5,0x32), (0x253,0x20), (0x236,4), (0x238,0xe7),
                          (0x238,0xeb), (0x238,0xe4), (0x257,0x26)):
        altered = data.copy()
        if offset:
            altered[offset] = value
        path.write_bytes(altered)
        query = "explain entry 128"
        a, b, c = run(exe, path, [query, "decompile entry 128", query])
        assert a["lines"] == c["lines"]
        for answer in (a,b):
            assert ("switch (" in text(answer)) == (offset == 0), (offset, answer)
        if not offset:
            slots = run(exe, path, ["explain 1027[*] 16"])[0]
            assert [r["rva"] for r in slots["lines"]] == targets, slots


def dispatch_order(exe, path):
    conditional_target(exe, path)
    widened_spill(exe, path)
    masked_after_address(exe, path)
    retried_selector(exe, path)
    # A join between LEA and MOVZX retains the resolved targets but loses
    # the byte-table marker. Its block can precede the first marked one.
    # The recursive arm needs a nonvolatile base from that same table.
    for joined in (0, 1):
        entry = 0x1010
        code = bytearray(B("53 4883ec40"))
        loads, destinations = [], []
        for i in range(8):
            if i:
                destinations.append(entry+len(code))
            if i == 7:
                code += direct(0xe8, entry+len(code), entry)
            else:
                code += B("488d1d")+bytes(4)
                loads.append(len(code)-4)
            if i == joined:
                code += B("85c9 7401 90")
            code += B("0fb606 ff24c3")
        destinations.append(entry+len(code))
        code += FIFTH+REGS
        pc = entry+len(code)
        code += direct(0xe8, pc, 0x1000)+B("4883c440 5b c3")
        for change in ("", "missing", "reordered"):
            data, starts = program([LEAF, code])
            assert starts[1] == entry
            append_unwind(data, ["01000000", "01050200 0572 0130"])
            section = 0x98+240+40
            base, size, raw = struct.unpack_from("<III", data, section+12)
            va, = struct.unpack_from("<Q", data, 0x98+24)
            data += bytes(-size % 8)
            table = base+len(data)-raw
            for i, offset in enumerate(loads):
                selected = table+2048 if change and i == joined else table
                struct.pack_into("<i", data, 0x200+entry-0x1000+offset, selected-entry-offset-4)
            arms = [va+dest for dest in destinations]
            data += struct.pack("<8Q", *arms)*32
            if change:
                if change == "missing":
                    arms[3] = arms[2]
                else:
                    arms[3], arms[2] = arms[2], arms[3]
                data += struct.pack("<8Q", *arms)*32
            size = len(data)-raw
            struct.pack_into("<III", data, section+8, size, base, size)
            struct.pack_into("<I", data, 0x98+16, entry)
            struct.pack_into("<I", data, 0x98+56, (base+size+4095) & ~4095)
            path.write_bytes(data)
            query = f"explain call:rva:{pc:x} 1"
            a, b = run(exe, path, [query, query], mode="--session-compact")
            assert text(a) == text(b) and ("sub_1000(" in text(a)) == (not change), (joined, change, a)


def vector_scratch(exe, path):
    # The null arm leaves XMM0 untouched. The other arm copies an
    # entire vector into a local and passes its address to a helper
    # beyond the short probe. Both the relay and the caller need proof.
    base, info, end = FRAME
    leaf = "01000000"

    def align(n):
        return (n+15) & ~15

    def check(post="660fefc0", *, before="", load="f30f6f01", store="0f29442420",
              take="8b01 03c2 410300 c3", nested=None, fallback="b801000000 c3", branch=False, after=""):
        copy = B(load+" "+store+" 4c8d442420 31d2")
        body = base+B("488b05f0ffffff 31c9 488708 4885c9 74")+bytes([len(copy)+5])+copy
        helper = 0x1000+align(len(body)+5+len(end))
        root = body+direct(0xe8, 0x1000+len(body), helper)+end
        terminal = b"\x90"*1600+B(take)
        parts = [(root, info), (terminal, leaf)]
        follow = helper+align(len(terminal))
        if nested is not None:
            head = base+B("85c9 7405" if branch else "85c9")
            tail = B(nested)+end
            child = follow+align(len(head)+5+len(tail))
            parts += [(head+direct(0xe8, follow+len(head), child)+tail, info), (B(fallback), leaf)]
        entry = 0x1000+sum(align(len(p)) for p, _ in parts)
        body = base+B("ff13 "+before)
        pc = entry+len(body)
        body += direct(0xe8, pc, 0x1000)+B(post)
        if nested is not None:
            body += direct(0xe8, entry+len(body), follow)+B(after)
        data, starts = program([p for p, _ in parts]+[body+end])
        assert starts[1] == helper and starts[-1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, [f for _, f in parts]+[info])
        path.write_bytes(data)
        call = f"explain call:rva:{pc:x} 1"
        a, b, c = map(text, run(exe, path, [call, "explain entry 64", call], mode="--session-compact"))
        assert a == c and ("sub_1000(" in a) == ("sub_1000(" in b), (a, b, c)
        return "sub_1000()" in a

    # Memory MOVSS and MOVSD zero the upper lanes. Register copies
    # preserve them. Partial writes must cover all paths and lanes.
    for good in ("660fefc0", "f30f1003", "f20f1003", "0f1203 0f1603", "0f1603 f20f10c1",
                 "62f17c8928c1", "85ff 7404 660fefc0 660fefc0"):
        assert check(good), good
    for bad in ("", "f30f10c1", "f20f10c1", "0f1603", "f30f10c1 0f1603", "62f17c0928c1",
                "0f1603 660f7ec0 0f1203", "f20f10c1 0f1703 0f1603", "85ff 7404 660fefc0",
                "85ff 7404 660f7ec0 660fefc0", "ff13 660fefc0", "ffe3", "cc"):
        assert not check(bad), bad
    for bad in (dict(load="f20f1001"), dict(store="f20f11442420"), dict(store="0f29442408"),
                dict(take="4401c8 c3"), dict(take="660f7ec8 c3"), dict(before="31c9"), dict(before="0f57c0")):
        assert not check(**bad), bad

    # The next call takes an independent ECX and tests a leaf's AL,
    # or returns a status itself. Check both return channels.
    status = "84c0 7402 31c0"
    leaf_test = dict(post="b901000000", nested=status)
    assert check(**leaf_test)
    for bad in (dict(fallback="c3"), dict(fallback="b001 c3"), dict(fallback="660f7ec0 b801000000 c3"),
                dict(post="b101"), dict(nested="84c0 31c0"), dict(nested=status+" 660f7ec0"),
                dict(after="660f7ec0")):
        assert not check(**(leaf_test | bad)), bad
    conditional = dict(post="b901000000", branch=True, nested="31c0", fallback="660fefc0 c3")
    assert check(**conditional, after=status)
    for bad in ("", "84c0 7400 31c0", "85c0 7402 31c0", status+" 660f7ec0", status+" ffe3"):
        assert not check(**conditional, after=bad), bad


def compared_relay(exe, path):
    # The key is compared in the caller, used again at a later
    # transfer in the target and kept in R12D while its old position
    # carries the address of the first stack input.
    base, info, end = FRAME
    group = B("48897c2420 4889d9 4889f2 4d89e1")
    peer = B("41b803000000")+group
    reset, clobber = B("ff13"), B("488d4c2438 ff13 830001")
    key = B("458b4508 453b4304 7501 90")

    def rows(setups, *, helper="498b00", save="4589c4", restore="4589e0",
             consume="480307 480306 31c0", frame=True, earlier=None):
        head = B("4154 57 56 53 4883ec28 "+save+" 4889cf 4889d6 4c89cb 4c8d442470")
        tail = B(restore+" 4889f9 4889f2 4989d9 ff13 488b442470 "+consume+" 4883c428 5b 5e 5f 415c c3")
        child = (0x1000+len(head)+5+len(tail)+15) & ~15
        root = head+direct(0xe8, 0x1000+len(head), child)+tail
        callee = (base+B(helper)+end, info) if frame else (B(helper+" c3"), "01000000")
        if earlier:
            entry = child+((len(callee[0])+15) & ~15)
            setups[0] = earlier+direct(0xe8, entry+len(base)+len(earlier), 0x1000)+setups[0]
        parts = [(root, "01090500 0942 0530 0460 0370 02c0 0000"), callee]
        sites = chain_view(exe, path, parts, setups)
        return ["sub_1000(" in row for row in sites]

    # Only A is itself a usable peer. B had a prior indirect store,
    # but has a fresh group after it. Excluding the owner of each
    # trial must still distinguish them in either cache order.
    a, b = reset+key+group, clobber+key+group
    assert rows([a, b, peer])[:2] == [False, True]
    assert rows([b, a, peer])[:2] == [True, False]
    assert rows([peer, peer, a])[-1]
    assert rows([a, peer, peer])[0]
    # Read, increment, write back through the pointer. Only the first
    # load sees the original whole slot. A late or narrow read cannot
    # establish the same evidence independently of the store.
    assert rows([a, peer, peer], helper="498b00 4883c001 498900")[0]
    assert not rows([a, peer, peer], helper="418b00 498908")[0]
    assert not rows([a, peer, peer], helper="41c6400741 498b00")[0]
    assert not rows([a, peer], earlier=a)[0]
    assert not rows([a, peer, peer], earlier=peer+B("48897c2428"))[0]

    for bad in (dict(save="4589d4"), dict(restore="4589e8"), dict(restore="4589e0 41b001"),
                dict(helper="418b00"), dict(helper="498908 498b00"), dict(helper="498b4008"),
                dict(helper="498b00 41b403"), dict(helper="498b00 440f45e0"),
                dict(consume="480307 31c0"), dict(consume="480306 31c0"), dict(frame=False)):
        assert not rows([a, peer, peer], **bad)[0], bad
    for guard in ("4585c0 7501 90", "4183f801 7501 90", "453b4304 7500", "453b4304 90 7501 90",
                  "453b4304 7501 90 41b001", "453b4304 7501 90 660f6ed0"):
        assert not rows([reset+B("458b4508 "+guard)+group, peer, peer])[0], guard


def duplicate_double(exe, path):
    # The low and high halves of a duplicated qword both depend on
    # the low input. Query high dwords by leaving a MOVHLPS use.
    def sources(code):
        dup = B(code)
        path.write_bytes(program([dup+B("0f12d0 c3")])[0])
        end = 0x1000+len(dup)
        queries = [f"origin {end:x},xmm0.u128", f"origin {end:x},xmm0.lo64",
                   f"origin {end+3:x},xmm2.lo64", f"origin {end+3:x},xmm2.lo32"]
        return tuple(map(text, run(exe, path, queries)))

    for code in ("f20f12c3", "c5fb12c3", "c5ff12c3", "62f1ff0812c3", "62f1ff4812c3"):
        whole, low, high, word = sources(code)
        for row in (whole, low, high):
            assert "entry xmm3.f64" in row and "entry xmm0" not in row, row
        assert "entry xmm3.f32" in word, word
    for code in ("f20f12c0", "c5fb12c0", "62f1ff0812c0"):
        whole, _, high, _ = sources(code)
        assert "entry xmm0.f64" in whole and "entry xmm0.f64" in high, (whole, high)

    # A merging mask can keep either old half. With a known mask
    # the inactive half cannot suppress the other's source.
    start = "0f28c1 "
    for mask in range(4):
        setup = start+"b8"+struct.pack("<I", mask).hex()+" c5f892c8 "
        whole, low, high, _ = sources(setup+"62f1ff0912c3")
        assert ("xmm3.f64" in whole) == bool(mask), whole
        assert ("xmm1" in whole) == (mask != 3), whole
        assert ("xmm3.f64" in low) == bool(mask & 1), low
        assert ("xmm3.f64" in high) == bool(mask & 2), high
        whole, low, high, _ = sources(setup+"62f1ff8912c0")
        assert ("entry xmm1.f64" in whole) == bool(mask), whole
        assert ("entry xmm1.f64" in low) == bool(mask & 1), low
        assert ("entry xmm1.f64" in high) == bool(mask & 2), high
    merged, zeroed = [sources(start+"62f1ff"+mode+"12c3")[0] for mode in ("09", "89")]
    assert "entry xmm1" in merged and "xmm3.f64" in merged, merged
    assert "xmm1" not in zeroed and "entry xmm3.f64" in zeroed, zeroed
    assert "entry xmm1 (" in sources(start+"62f1ff0912c0")[0]
    assert "base: entry rcx" in sources("f20f1201")[2]
    off = sources("31c0 c5f892c8 62f1ff891201")[0]
    assert "xmm0 = 0" in off and "base:" not in off, off


def table_call(exe, path, body, target_unwind, setup, destinations):
    table, caller = 0x2018, 0x1200
    pre, unwind, post = FRAME
    setup = pre+setup
    site = caller+len(setup)
    call = setup+direct(0xe8, site, 0x1000)+post
    query = f"explain call:rva:{site:x} 1"
    data, starts = program([body, call])
    assert starts == [0x1000, caller]
    struct.pack_into("<I", data, 0x98+16, caller)
    data += struct.pack("<4i", *(dest-table for dest in destinations))
    struct.pack_into("<III", data, 0x98+240+48, 40, 0x2000, 40)
    append_unwind(data, [target_unwind, unwind])
    path.write_bytes(data)
    first, _, again = map(text, run(exe, path, [query, "explain 1000", query], mode="--session-compact"))
    assert first == again
    return first

def deferred_inputs(exe, path):
    # The ordinary exit and a jump table share a tail. Two
    # selectors alias one arm. Only the last case reads position five
    # and carries its value through R10 to that already reached tail.
    table, caller = 0x2018, 0x1200

    def check(last=0x1060, case="4d89ca 4403542430", branch=0x1080):
        body = bytearray(b"\xcc"*512)
        head = B("53 8b01 83f803 7738 89c0 4c8d1d")
        head += struct.pack("<i", table-0x1000-len(head)-4)+B("49630483 4c01d8 ffe0")
        body[:len(head)] = head
        for at, code in ((0x40, "4989d2"), (0x50, "4d89c2"), (0x60, case)):
            move = B(code)
            move += direct(0xe9, 0x1000+at+len(move), branch if at == 0x60 else 0x1080)
            body[at:at+len(move)] = move
        tail = b"\x90"*265+B("4489d0 5bc3")
        body[0x80:0x80+len(tail)] = tail
        return table_call(exe, path, body, "01010100 01300000", REGS+FIFTH,
                          (0x1050, 0x1040, 0x1050, last))

    assert check() == "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)"
    for changed in (dict(last=0x1061), dict(last=caller), dict(last=0x5000), dict(branch=0x1008),
                    dict(case="4d89ca 4403542430 03442438"), dict(case="4d89ca 4403542430 4883ec08")):
        assert "sub_1000(" not in check(**changed), changed


def receiver_exit(exe, path):
    # Two arms share a RET. Only one tests a member of the original
    # receiver. The other leaves RAX alone regardless of the test case.
    # An opaque call after a write on a switch arm may echo RCX. An
    # indexed store on a different arm blocks full frame analysis.
    def check(probe, setup=B("ff13")+FIFTH+REGS):
        body = bytearray(b"\xcc"*512)

        def block(at, code, jump, to=0x50):
            segment = B(code+" "+jump)
            segment += struct.pack("b", to-at-len(segment)-1)
            body[at:at+len(segment)] = segment
            return at+len(segment)

        pos = block(0, "4883ec28 4989ca 4989d3 4585c0 4d85c9 837c245000", "74", 0x40)
        pos = block(pos, probe, "75")
        pos = block(pos, "ff4108 4489c0 83f803", "77")
        head = B("89c0 4c8d1d")
        head += struct.pack("<i", 0x2018-0x1000-pos-len(head)-4)+B("49630483 4c01d8 ffe0")
        assert pos+len(head) <= 0x40
        body[pos:pos+len(head)] = head
        block(0x40, "90", "eb")
        body[0x50:0x55] = B("4883c428 c3")
        block(0x68, "488911 ff1500010000", "eb")
        block(0x78, "488904cc", "eb")
        block(0x88, "4889c8", "eb")
        return table_call(exe, path, body, "01040100 04420000", setup,
                          (0x1068, 0x1078, 0x1088, 0x1050))

    for probe in ("833900", "41833a00", "41833a00 48895c2410"):
        assert check(probe) == "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)"
    # Testing RDX, storing through RCX, writing AL, conditionally
    # writing RAX and implicitly using it must all defeat this proof.
    for probe in ("833a00", "41833a00 8911", "41833a00 88d0", "41833a00 4889c8",
                  "41833a00 480f44c1", "41833a00 4899"):
        assert "sub_1000(" not in check(probe), probe
    for setup in (FIFTH+REGS, B("ff13")+fork(FIFTH)+REGS, B("ff13")+FIFTH+REGS[:-6],
                  B("ff13")+FIFTH+B("c744242809000000")+REGS):
        assert "sub_1000(" not in check("41833a00", setup), setup

def killed_inputs(exe, path):
    # CMOV keeps R8's upper bytes in R9D. Three diamonds share one
    # long suffix that consumes only R9B. Replaying the suffix from
    # each arm would exhaust the 48-instruction allowance.
    def check(arm="6690", branches=3, pad=12, read="410fb6c1"):
        side = B(arm)
        diamond = B("4584c9 74")+bytes([len(side)])+side
        body = B("8b01 41b000 4531c9 85d2 450f45c8")
        body += diamond*branches+B("90")*pad+B(read+" c3")
        caller = 0x1000+(len(body)+15)//16*16
        return pe_call(exe, path, [body], "4889d9 ba02000000", slots=(0x1000, caller))

    assert "sub_1000(rbx,edx=2)" in check()
    # A nonterminating arm, a memory address, a high-byte read, and
    # exhaustion of either bound cannot certify an overwrite.
    for changed in (dict(arm="ebfe"), dict(arm="418b01"), dict(arm="448909"),
                    dict(read="410fb7c1"), dict(branches=4), dict(pad=43)):
        value = check(**changed)
        assert "sub_1000(rbx,edx=2,r8d)" in value, (changed, value)


def checked_amount(exe, path):
    # The page walker checks RAX. Redistributing that exact value after
    # the call is a valid source for SUB RSP even if RAX is overwritten.
    helper = B("5150 483d00100000 488d4c2418 7219 4881e900100000 "
               "48830900 482d00100000 483d00100000 77e7 4829c1 48830900 5859c3")

    def case(gap, *, pad=0, displacement="48", probe=helper):
        body = B("55 4883ec40 488d6c2440 4189ca 4183e27f 428d049513000000 83e0f0") + B("90")*pad
        body += direct(0xe8, 0x1040+len(body), 0x1000)
        body += B(gap+" 4c29dc 4989e3 43895493"+displacement)
        body += B("8b4530 0301 03c2 4401c0 4401c8 4889ec 5d c3")
        owner = 0x1040+(len(body)+15)//16*16
        head = B("4883ec38 c744242009000000 4889d9 ba04000000 41b803000000 41b902000000")
        pc = owner+len(head)
        data, offsets = program([probe, body, head+direct(0xe8, pc, 0x1040)+B("4883c438 c3")])
        assert offsets == [0x1000, 0x1040, owner]
        append_unwind(data, ["01000000", "010a0345 0a03 0572 0150 0000", "01040100 04620000"])
        struct.pack_into("<I", data, 0x98+16, owner)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        one, whole, again = map(text, run(exe, path, [ask, "explain entry", ask],
                                         mode="--session-compact"))
        assert one == again and one in whole, (one, whole, again)
        return "sub_1040(rbx,edx=4,3,2,mem32[rsp+32]=9)" in one

    for gap in ("4989c3 31c0", "4989c3 31c0 4c89d8", "4993 31c0", "4c8d18 31c0"):
        assert case(gap), gap
        assert not case(gap, displacement="49"), gap
    for gap in ("4189c3", "4193", "4989c3 41b301", "4989c3 4585c0 4d0f45d8", "4989c3 4983c310",
                "4989c3 4883ec10", "4989c3 85d2 7403 41b301"):
        assert not case(gap), gap
    # Fifteen bytes from the first mask through the rounding operation.
    assert case("4989c3", pad=145)
    assert not case("4989c3", pad=146)

    # A helper can preserve the bank without checking every page. Both
    # compares and both decrements must agree on the page size. Branches
    # must land exactly on the loop and tail, and restores match saves.
    assert case("4989c3", probe=B("f30f1efa 90")+helper)
    for pos, byte in ((5, 8), (19, 8), (29, 8), (35, 8), (14, 24), (14, 26),
                      (39, 0xe6), (39, 0xe8), (47, 0x59)):
        changed = helper[:pos]+bytes([byte])+helper[pos+1:]
        assert not case("4989c3", probe=changed), (pos, byte)


def balanced_kills(exe, path):
    # A long continuation after a full overwrite cannot consume the
    # budget needed to verify an overwrite on the other branch.
    def check(arm, reverse):
        first = B("8b01 41b000 4531c9 85d2 450f45c8 4584c9")
        long = B("4531c9") + B("90")*52 + B("c3")
        short = B(arm+" c3")
        fall, taken = (short, long) if reverse else (long, short)
        body = first + B("74") + bytes([len(fall)]) + fall + taken
        caller = 0x1000+(len(body)+15)//16*16
        return pe_call(exe, path, [body], "4889d9 ba02000000", slots=(0x1000, caller))

    for reverse in (False, True):
        assert "sub_1000(rbx,edx=2)" in check("4531c9", reverse)
        assert "sub_1000(rbx,edx=2,r8d)" in check("410fb7c1", reverse)


def bounded_decode(exe, path):
    # Two matching callers can independently support a bounded input
    # bank. They cannot explain a malformed stream on a sibling edge.
    prefix = B("89c8 01d0 4401c0 85c0 7501 c3 4531c9 660fefc0 660fefc9 660fefd2 660fefdb")
    long = B("90")*1100 + B("31c0 c3")
    setup = B("53 4883ec30 41b807000000 ba02000000 b903000000")
    caller = setup + bytes(5) + B("4883c430 5b c3")
    # The short arm can be the taken target or reached via a fallthrough
    # jump. The long arm exceeds the ordinary and refined prefix budgets.
    for branch in ("0f84", "7405 e9"):
        start = prefix + B(branch) + struct.pack("<i", len(long)) + long
        for last in ("31c0 c3", "0f3f", "0f"):
            data, locs = program([B("c3"), start+B(last), caller, caller])
            for address in locs[2:]:
                pc = address + len(setup)
                offset = pc-0x1000+512
                data[offset:offset+5] = direct(0xe8, pc, locs[1])
            append_unwind(data, ["01000000", "01000000"])
            path.write_bytes(data)
            commands = [f"explain {x:x}" for x in locs[2:]]
            for ordered in (commands, commands[::-1]):
                rows = list(map(text, run(exe, path, [*ordered, ordered[0]])))
                assert rows[0] == rows[1] == rows[2], rows
                if last == "31c0 c3":
                    assert "sub_1010(3,edx=2,7)" in rows[0], rows
                else:
                    assert "sub_1010(" not in rows[0] and "r8d=7" in rows[0], rows


def guarded_arrivals(exe, path):
    # Each fork has an extra R8D consumer. The reduced projection
    # can remove it only when every feasible arrival rules it out.
    def result(code, arm):
        body = B("89c8 01d0 " + code + " " + arm)
        caller = 0x1000 + (len(body)+15)//16*16
        return pe_call(exe, path, [body], "b907000000 ba04000000", slots=(0x1000, caller))

    for arm in ("7403 4401c0 c3", "7501 c3 4401c0 c3"):
        for code in ("4189d2 41c1e208 4584d2",          # low byte shifted out
                     "4189d2 4183e207 41f6c208",       # only bit 3 tested
                     "85c9 7405 4531d2 eb03 4531d2 4585d2",
                     "4531d2 4585d2 7403 4401c0 4531d2 4585d2"):
            row = result(code, arm)
            assert "sub_1000(7,edx=4)" in row, (code, arm, row)
        for code in ("4189d2 41c1e207 4584d2",          # one live bit
                     "4189d2 4183e20f 41f6c208",
                     "4189d2 4183e207 41b208 41f6c208",
                     "41ba00010000 41b200 4585d2"):
            row = result(code, arm)
            assert "sub_1000(7,edx=4,r8d)" in row, (code, arm, row)
        for join in ("4531d2 eb03 41b201", "41b201 eb03 4531d2"):
            row = result("85c9 7405 " + join + " 4585d2", arm)
            assert "sub_1000(7,edx=4)" not in row, (join, arm, row)


def saved_above_arguments(exe, path):
    # An entry value saved above the outgoing dword can be restored
    # into unrelated registers. Two other caller bodies must agree
    # about the stack extent, even if this owner contains more sites.
    def case(*, save="4c89442428", left="4c8b542428 4c01d0", right="488b542428 4839da 7602 31c0",
             peers=2, reverse=False, competing=False, child="", prep="", nested=(), setup=FIFTH+REGS,
             straight=False, callback=None):
        before, unwind, end = FRAME
        parts, sites = list(nested) or [LEAF], []
        fall, taken = B(left)+end, B(right)+end
        if child:
            parts.append(B(child))
            target, owner = program(parts+[B("c3")])[1][1:]
            pc = owner+len(before+B(save)+setup)+5+4+(len(taken) if reverse else 0)
            fall = B(prep)+direct(0xe8,pc+len(B(prep)),target)+fall
        index = len(parts)
        if reverse:
            fall, taken = taken, fall
        arms = B("85c0 74") + bytes([len(fall)]) + fall + taken
        if straight:
            arms = B("4c8b442428 498b10")+end
        for i in range(peers+1):
            start = program(parts+[B("c3")])[1][-1]
            extra = B("48c744242809000000") if competing and i == peers else b""
            prefix = before + (B(save) if not i else extra) + setup
            pc = start + len(prefix)
            parts.append(prefix + direct(0xe8, pc, 0x1000) + (end if i else arms))
            sites.append(pc)
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[index])
        forms = ["01040100 04420000"]*index if nested else ["01000000"]*index
        append_unwind(data, forms + [unwind]*(peers+1))
        if callback is not None:
            from test_d_call_definitions import callback_cell
            callback_cell(data, entries[index] if callback == "other" else callback)
        path.write_bytes(data)
        exact = f"explain call:rva:{sites[0]:x} 1"
        full = f"explain {entries[index]:x} 128"
        peer = f"explain {entries[-1]:x} 128"
        commands = [peer, full, exact] if reverse else [exact, full, peer]
        rows = list(map(text, run(exe, path, commands + commands[::-1], mode="--session-compact")))
        assert rows == rows[::-1], rows
        focused = rows[2] if reverse else rows[0]
        for label in ("sub_1000(", "if Win64 frames"):
            assert (label in focused) == (label in rows[1]), rows
        return focused

    # The helper crosses the last observed slot. Even with an open
    # layout the selected row must show the actual load once, unless
    # overwritten, and preserve the resolved address of the store.
    pro, end = B("4883ec28"), B("4883c428 c3")
    prefix = pro+B("4c8b542450 488b01 4801d0 4c01c0 4c01c8 4c01d0")
    dest = (len(prefix)+5+len(end)+15) & ~15
    parts = [prefix+direct(0xe8, len(prefix), dest)+end, pro+B("8b442455")+end]
    load, store = B("498b542430"), B("488d442430 4889442420")
    for i, setup in enumerate((load+store, store+load, load+store+B("ba07000000"))):
        row = case(nested=parts, setup=setup+B("41b908000000 4889f1 4d89f0"))
        assert ("[r12+48]" in row) == (i<2) and "sub_1000(" not in row, row
        assert row.count("mem64[rsp+32]") == 1 and "rsp+48" in row, row

    # A separately addressed object begins one byte past a disputed
    # save. Both source banks and both reload patterns must reject
    # reads/writes which touch either end of the caller-owned interval.
    for register in (False, True):
        if register:
            setup = FIFTH+B("488d4c2430")+REGS[3:]
            head = pro+B("8b442450 4801d0 4c01c0 4c01c8")
        else:
            setup = B("488d442430 4889442420")+REGS
            head = pro+B("4c8b542450 488b01 4801d0 4c01c0 4c01c8")
        prefix = head+B("4885c9" if register else "4c89d1")
        addr = (len(prefix)+5+len(end)+15) & ~15
        parent = prefix+direct(0xe8, len(prefix), addr)+end
        for off in (0, -1, -8, 20, 21):
            disp = bytes([off&255])
            child = pro+B("8b41")+disp+end
            load = head+B("0341" if register else "410342")+disp+end
            store = head+B("8941" if register else "418942")+disp+end
            for parts in ((load,), (store,), (parent, child)):
                for straight in (True, False):
                    row = case(nested=parts, setup=setup, straight=straight)
                    ok = 0<=off<=20
                    assert ("sub_1000(" in row) == ok, (parts, straight, row)
                    assert ("if Win64 frames" in row) == (ok and len(parts)>1), row
        # An apparently separate object can itself hold a pointer
        # back into the disputed save. Its contents are not plain data.
        aliased = B("488d442428 4889442430")+setup
        row = case(nested=(head+B("488b01" if register else "498b02")+B("8b00")+end,),
                   setup=aliased, straight=True)
        assert "sub_1000(" not in row, row


    # Only a child borrows its caller's private area. A root-level
    # indirect tail, an inherited address, or an initialized local
    # label cannot be closed by a general frame convention.
    prefix = pro+B("8b442450") + LEAF[4:-1]
    next_pc = 0x1000+len(prefix)+5+len(end)
    dest = (next_pc+15) & ~15
    parent = prefix+direct(0xe8, 0x1000+len(prefix), dest)+end
    for slot, before_jump, ok in (("other", "", True), (0, "", False), (dest, "", False),
                                   ("other", "488d4c2410", False)):
        start = pro+B(before_jump+" 4883c428 ff25")
        child = start+struct.pack("<i", 0x2200-dest-len(start)-4)
        row = case(nested=(parent, child), callback=slot)
        assert ("if Win64 frames" in row) == ok and ("sub_1000(" in row) == ok, (slot, before_jump, row)
    start = prefix+B("4883c428 ff25")
    arm = start+struct.pack("<i", 0x2200-0x1000-len(start)-4)
    assert "sub_1000(" not in case(nested=(arm,), callback="other")

    # A method load, explicit null check and a restored child frame
    # only qualify a conditional extent. A stale test, truncated load,
    # untested arm, or root transfer must never authorize that boundary.
    for get, cond, change, ok in (
        ("488b4008", "4885c0 74", "", True),
        ("8b4008", "4885c0 74", "", False),
        ("488b4008", "85c0 74", "", False),
        ("488b4008", "4885c0 75", "", False),
        ("488b4008", "4885c0 74", "b000", False),
        ("488b4009", "4885c0 74", "", False)):
        exit_code = B(change+" 4883c428 ffe0")
        child = pro+B("488b4110 "+get+" "+cond)+bytes([len(exit_code)])+exit_code+end
        row = case(nested=(parent, child))
        assert ("if Win64 frames" in row) == ok and ("sub_1000(" in row) == ok, (get, cond, change, row)
        assert "sub_1000(" not in case(nested=(prefix+child[len(pro):],))

    # A disputed word follows argument five. Its full reload proves
    # a caller save only if the nested byte accesses stay in range.
    def extent(leaf, *stages, expected="physical", resume=b"", reverse=False):
        helpers = []
        for stage in stages or (b"",):
            prefix = B("4883ec28")
            if not helpers:
                prefix += B("8b442450") + LEAF[4:-1]
            prefix += stage
            after = (b"" if helpers else resume) + B("4883c428 c3")
            target = (len(prefix)+5+len(after)+15) & ~15
            helpers.append(prefix+direct(0xe8, len(prefix), target)+after)
        # Give the last helper a real frame too. Its incoming private
        # area ends at displacement 0x28+0x30 from adjusted RSP.
        helpers.append(B("4883ec28")+leaf+B("4883c428 c3"))
        # A restore to the original register and a reload on both
        # branch arms must enforce the same nested byte limit.
        for straight in (False, True):
            row = case(nested=helpers, reverse=reverse, straight=straight)
            seen = ("conditional" if "if Win64 frames" in row else
                    "strict" if "sub_1000(" in row else "physical")
            assert expected == seen and "rsp+32" in row, (leaf, stages, row)

    for reverse in (False, True):
        assert "mem32[rsp+32]=7)" in case(reverse=reverse)
        low, high = B("31d2"), B("48ba0000000001000000")
        paths = fork(high, low) if reverse else fork(low, high)
        extent(paths+B("8b449454"), reverse=reverse)
    for code in ("8b442454", "0f10442448", "31d2 8b449454", "48c7c2ffffffff 8b449458"):
        extent(B(code), expected="strict")
    for code in ("8b442455", "0f10442449", "baffffffff 8b449458", "8b449454", "8b842488000000"):
        extent(B(code))
    extent(B("ffd0"), expected="conditional")
    extent(B("488d542410 ffd0"))
    extent(B("ffd0 8b442455"))

    # Pass a local address in a home word, then through a further
    # helper. A different stored high byte or a path with a shifted
    # address cannot share the nearer bound.
    take = B("4c8d542410 4c891424 4531d2")
    relay = B("4c8b5c2430 4c891c24 4531db")
    get = B("4c8b5c2430")
    for stages in ((take,), (take, relay), (take+B("c644240800"),)):
        extent(get+B("418b4314"), *stages, expected="conditional")
        extent(get+B("418b4315"), *stages)
    extent(get+B("418b4314"), take+B("c644240700"))
    for after in (B("8b4015"), B("66b80000 8b4015"), fork(B("31c0"), B("8b4015"))):
        extent(B("488b442430"), take, resume=after)
    extent(B("488b442430"), take, resume=B("31c0"), expected="conditional")
    # A disjoint POP or bounded SIB load cannot consume an unrelated
    # spill. Both the overlap and the one-byte overrun must stay open.
    extent(B("53 5b")+get+B("418b4314"), take, expected="conditional")
    extent(B("53 4c8b5c2438 4c891c24 5b 8b4315"), take)
    extent(B("83e203 8b449410")+get+B("418b4314"), take, expected="conditional")
    extent(B("83e203 8b449425"), take)
    # An independent helper can preserve a pointer in our private
    # area. Its writes to this word, even partial ones, veto the proof.
    private = B("4c8d542410 4c89542420 4531d2")
    reload = B("4c8b542420 418b420c")
    extent(B("c744244c00000000"), private, resume=reload, expected="conditional")
    for clobber in ("c744244d00000000", "c644245700", "48c744245000000000", "c70100000000"):
        extent(B(clobber), private, resume=reload)
    # Reading a distinct word after the call does not reload the
    # address. Move the read onto the spill, even partially, and the
    # unclassified helper write must again prevent a bounded claim.
    opaque = B("c70100000000")
    extent(opaque, private, resume=B("8b442410"), expected="conditional")
    extent(opaque, private, resume=B("4c8b542420 418b420c"))
    extent(opaque, private, resume=B("48837c242000"))
    extent(opaque, private, resume=B("8b44241f"))
    extent(B("90"), private, resume=B("4c8b542420 418b4215"))
    extent(B("90"), take, resume=B("4c8b1424 418b4214"))
    extent(B("48837c243000")+get+B("418b4314"), take, expected="conditional")
    extent(B("48837c243000")+get+B("418b4315"), take)
    extent(B("ffd0 48837c243000")+get+B("418b4314"), take, expected="conditional")
    extent(B("ffd0 48837c243000")+get+B("418b4315"), take)
    for join in (fork(private), fork(B("90"), private)):
        extent(B("90"), join, expected="conditional")
        extent(B("90"), join, resume=reload)

    for reverse in (False, True):
        # The other arm supplies the comparison witness. This arm must
        # still reload the saved version, not a whole or partial overwrite
        # through a copy of RSP. Test both sides of the eight-byte range.
        for alias, ok in (("4989e3 49894328", False), ("4989e3 41894326", False),
                          ("4989e3 4189432e", False), ("4989e3 49894320", True),
                          ("4989e3 49894330", True), ("4c8d5c2430 498943f8", False),
                          ("4c8d5c2430 49894308", True), ("4989e3 41b328 49894328", False),
                          ("4989e3 490fbb4320", False),
                          ("4989e3 4885c0 7404 4983c308 49894328", False)):
            row = case(left=alias+" 4c8b542428 4c01d0", reverse=reverse)
            assert ("sub_1000(" in row) == ok, (alias, row)
        # A later CALL pushes another return address. Its home writes
        # are disjoint, but [callee RSP+48] aliases [caller RSP+40].
        for prep, child, ok in (("", "c3", True), ("", "4889442408 c3", True),
                                ("4889442430", "c3", True), ("4889442428", "c3", False),
                                ("", "4889442430 c3", False), ("", "8944242e c3", False),
                                ("", "ffe0", False), ("", "ffd0 c3", False),
                                ("488d4c2428", "488901 c3", False),
                                ("488d4c242b", "8901 c3", False),
                                ("488d44242a 4889442420", "488b4c2428 8901 c3", False),
                                ("4883c410 4883ec10", "c3", False)):
            row = case(prep=prep, child=child, reverse=reverse)
            assert ("sub_1000(" in row) == ok, (prep, child, row)
        for left, ok in (("4c8b542428 4c8b5c2430 4d01da", True), ("4c8b542428", False),
                         ("4c8b542428 448b5c2430 4d01da", False)):
            row = case(save="4c89442428 4c894c2430", left=left,
                       right="488b542428 488b4c2430 488902 488901", reverse=reverse)
            assert ("sub_1000(" in row) == ok, (left, row)
    for bad in (dict(peers=1), dict(peers=3, competing=True), dict(save="4489442428"),
                dict(save="4c89442428 488d742429"), dict(left=""), dict(left="448b542428"),
                dict(left="48c744242801000000 4c8b542428"), dict(left="75fe 4c8b542428"),
                dict(left="4883ec10 4c8b542428 4883c410"), dict(right="488b542428"),
                dict(right="488b542428 4839da 7600 31c0"), dict(right="488b542428 4839d2 7602 31c0"),
                dict(right="488b542428 4885d2 7202 31c0"),
                dict(right="488b542428 4889c2 488902")):
        row = case(**bad)
        assert "sub_1000(" not in row, (bad, row)


def classified_helper(exe, path, head, leaf, prep, count, reverse, offset=0):
    tail = B("0303 4883c420 5b c3")
    start = 0x1000 + ((len(head)+5+len(tail)+15)//16)*16
    wrapper = head + direct(0xe8, 0x1000+len(head), start+offset) + tail
    parts, pcs = [wrapper, B(leaf)], []
    before, unwind, end = FRAME
    for _ in range(count):
        prefix = before + prep
        pc = program(parts+[B("c3")])[1][-1] + len(prefix)
        parts.append(prefix + direct(0xe8, pc, 0x1000) + end)
        pcs.append(pc)
    data, entries = program(parts)
    struct.pack_into("<I", data, 0x98+16, entries[2])
    append_unwind(data, ["01050200 0532 0130", "01000000"]+[unwind]*count)
    table = struct.unpack_from("<I", data, 0x98+240+40+20)[0]
    data[table+12:table+12*(count+1)] = data[table+24:table+12*(count+2)]
    struct.pack_into("<I", data, 0x98+140, 12*(count+1))
    path.write_bytes(data)
    commands = [f"explain call:rva:{pc:x} 1" for pc in pcs]
    commands += [f"explain {entry:x} 128" for entry in entries[2:]]
    if reverse:
        commands.reverse()
    rows = list(map(text, run(exe, path, commands + commands[::-1], mode="--session-compact")))
    assert rows == rows[::-1], rows
    return rows[:len(commands)]


def unframed_classifier(exe, path):
    # A Win64 entry in an independently delimited alignment gap has
    # no .pdata row. Only the scalar after a whole-register copy reaches
    # the exponent test. Preserve the normal peer and producer checks.
    classifier = "66480f7ec0 48c1e834 25ff070000 3dff070000 7402 31c0 c3"

    def case(leaf=classifier, prep="ff5308 4889d9 f20f100e", move="0f28c1",
             count=2, reverse=False, offset=0):
        head = B("53 4883ec20 4889cb") + B(move) + B("31d2")
        return classified_helper(exe, path, head, leaf, B(prep), count, reverse, offset)

    for reverse in (False, True):
        for branch in ("7402", "7502"):
            rows = case(classifier.replace("7402", branch), reverse=reverse)
            assert all("sub_1000(" in row and ",xmm1.f64)" in row for row in rows), rows
    reject = [dict(count=1), dict(prep="ff5308 4889d9 f30f100e"), dict(prep="ff5308 4889d9 0f28ce"),
              dict(prep="ff5308 4889d9 f20f100e 660f7eca"), dict(move="0fc6c101"),
              dict(leaf="90 "+classifier, offset=1)]
    for prefix in ("ffd1", "4889c3", "4883ec10 4883c410", "488901", "0f28f2", "0f28c2"):
        reject.append(dict(leaf=prefix+" "+classifier))
    for old, new in (("c3", "0f"), ("7402", "7400"), ("7402", "747f"), ("c3", "c20800"),
                     ("c3", "ffe1"), ("c3", "66c3"), ("e834", "e833"), ("3dff", "3dfe")):
        reject.append(dict(leaf=classifier.replace(old, new)))
    for bad in reject:
        rows = case(**bad)
        assert all("sub_1000(" not in row for row in rows), (bad, rows)


def checked_scalar_stack(exe, path):
    # Register ordinals two through four reach a direct leaf at
    # unrelated positions. The wrapper itself consumes the stack dword.
    leaf = "66480f7ec0 48c1e834 25ff070000 3dff070000 7402 31c0 01d0 4401c0 4401c8 c3"
    guard = "66480f7ef3 4889da 48c1ea20 4189d0 4181e00000f07f 4181f80000f07f"
    compare = "660f2ef6"

    def case(*, child=leaf, integer="4489c2 4589c8", relay="0f28c1", check=guard,
             test=compare, branch=0x75, parity=0x7a, bypass=False, extra="", copy="660f6fce",
             count=2, reverse=False):
        head = B("53 4883ec20 4889cb 448b542450") + B(relay + " " + integer + " 4589d1")
        submit = B(extra) + FIFTH + B("4889f1") + B(copy) + REGS[8:]
        observe = B(test) + bytes([parity, len(submit)+5])
        classify = B(check) + bytes([branch, len(observe)]) + observe
        before = B("66480f6ef2") + (B("85c974")+bytes([len(classify)]) if bypass else b"")
        return classified_helper(exe, path, head, child, before+classify+submit, count, reverse)

    for reverse in (False, True):
        rows = case(reverse=reverse)
        assert all("sub_1000(" in row and ",xmm1.f64,3,2," in row for row in rows), rows
    # A preceding unplaced write excludes this owner from corroboration.
    for count in (2, 3):
        rows = case(count=count, extra="41b311 410103")
        assert all(("sub_1000(" in row) == (count == 3) for row in rows), rows
    single = "660f7ec0 c1e817 25ff000000 3dff000000 7402 31c0 01d0 4401c0 4401c8 c3"
    guard32 = "660f7ef3 89da c1ea17 81e2ff000000 81faff000000"
    for parity in (0x7a, 0x7b):
        rows = case(child=single, check=guard32, test="0f2ef6", parity=parity)
        assert all("sub_1000(" in row and ",xmm1.f32,3,2," in row for row in rows), rows
    for child, copied, name in ((leaf, "f20f100e", "f64"), (single, "f30f100e", "f32")):
        rows = case(child=child, copy=copied)
        assert all("sub_1000(" in row and f",xmm1.{name},3,2," in row for row in rows), rows
    reject = [dict(count=1), dict(copy="f30f100e"), dict(child=single, copy="f20f100e"),
              dict(child=single), dict(check=guard32, test="0f2ef6"), dict(test="660f2ef7"), dict(test="0f2ef6"),
              dict(test="0f57f6 660f2ef6"), dict(test="660f2ef6 85c0"),
              dict(test="660f2ef6 90"), dict(parity=0x74), dict(branch=0x74),
              dict(bypass=True), dict(extra="ffd0"), dict(extra="66480f6ef7"),
              dict(extra="ba05000000"), dict(copy="660f6fcf"),
              dict(copy="660f6fce 660f70c901"), dict(relay="660f70c101"),
              dict(integer="4489c2 4589c8 31d2"), dict(integer="4489c2 4589c8 b201"),
              dict(check=guard.replace("ea20", "ea1f")), dict(check=guard.replace("4189d0", "664189d0")),
              dict(check=guard.replace("e00000f07f", "e00000e07f")),
              dict(check=guard.replace("f80000f07f", "f80000d07f")),
              dict(child=leaf.replace("e834", "e833")), dict(child=leaf.replace("4401c0", "90")),
              dict(child=leaf.replace("01d0", "4801d0")), dict(child=leaf.replace("7402", "7400"))]
    for bad in reject:
        rows = case(**bad)
        assert all("sub_1000(" not in row for row in rows), (bad, rows)

def sibling_vetoes(exe, path):
    # One opaque predecessor does not erase concrete counterevidence
    # on another. Repeat each case in both physical and query orders.
    frame, end = B("4883ec28"), B("4883c428 c3")
    reset = B("ff5308")
    target = frame + B("ff1500000100") + end

    def check(left, right, expect, fall=False):
        suffix = right if fall else right + B("eb00")
        branches = B("85ff74") + bytes([len(left)+2]) + left + bytes([0xeb, len(suffix)]) + suffix
        parts = [target]
        asks = []
        for group in (reset, reset, branches):
            entry = 0x1000 + sum((len(body)+15) & ~15 for body in parts)
            pc = entry + len(frame+group)
            parts.append(frame + group + direct(0xe8, pc, 0x1000) + end)
            asks.append(f"explain call:rva:{pc:x} 1")
        data, entries = program(parts)
        append_unwind(data, ["01040100 04420000"]*len(parts))
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        for jobs in (asks, asks[::-1]):
            replies = run(exe, path, jobs+jobs[:1], mode="--session-compact")
            assert text(replies[0]) == text(replies[-1]), replies
            row = text(replies[jobs.index(asks[0])])
            assert ("sub_1000()" in row) == expect, (left, right, expect, row)

    check(reset, reset, True)
    opaque = B("0fc8")
    for setup in ("89c1", "f20f1003", "c744242401000000"):
        arg = reset + B(setup)
        check(opaque, arg, False)
        check(arg, opaque, False)
        check(opaque, arg, False, fall=True)


def sibling_stack_origins(exe, path):
    # Both submissions reuse RAX after the first store. The saved
    # physical position must outlive the temporary register's value.
    target = B("8b442428 4803442430 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3")
    low = B("8b442470 89442420")
    high = B("488b442478 4889442428")

    def check(sequence, valid):
        parts, asks = [target], []
        for body in (low + high, sequence):
            start = 0x1000 + sum((len(op)+15) & ~15 for op in parts)
            prefix = B("4883ec48") + body
            call = start + len(prefix)
            asks.append(f"explain call:rva:{call:x} 1")
            parts.append(prefix + direct(0xe8, call, 0x1000) + B("4883c448 c3"))
        data, entries = program(parts)
        append_unwind(data, ["01000000"] + ["01040100 04820000"]*2)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        for jobs in (asks, asks[::-1]):
            replies = run(exe, path, jobs + jobs[:1], mode="--session-compact")
            row = text(replies[jobs.index(asks[0])])
            assert text(replies[0]) == text(replies[-1]), replies
            assert ("sub_1000(" in row) == valid, (sequence, row)
            if valid:
                assert "entry.slot5.u32,entry.slot6.u64" in row, row

    check(high + low, True)
    for prefix in (low + low, B("8b442470 b400 89442420"), B("8b442471 89442420"),
                   B("8b442470 89442474 89442420"), B("8b442470 89c3 895c2420")):
        check(prefix + high, False)


def copied_call(exe, path):
    def check(target, *, first="4889cb", submit="8b442460 89442420", trailing="837b0800",
              outer="c744242007000000 41b902000000 41b803000000 4889f2 4889d9",
              main="", reverse=False, helpers=()):
        parts = [target, *helpers]
        before = B("53 4883ec30 " + first + " " + submit)
        wrapper = 0x1000 + sum((len(p) + 15) & ~15 for p in parts)
        site = wrapper + len(before)
        parts.append(before + direct(0xe8, site, 0x1000) + B(trailing + " 4883c430 5b c3"))
        caller = wrapper + ((len(parts[-1]) + 15) & ~15)
        body = FRAME[0] + B(main + " " + outer)
        peer = caller + len(body)
        parts.append(body + direct(0xe8, peer, 0x1000 if helpers else wrapper) + FRAME[2])
        data, _ = program(parts)
        layouts = (["01040100 04620000"] + ["01040100 04420000"] * 2 + ["01000000"] * 2
                   if helpers else ["01000000"])
        append_unwind(data, layouts + ["01050200 05520130", FRAME[1]])
        struct.pack_into("<I", data, 0x98 + 16, caller)
        path.write_bytes(data)
        calls = [f"explain call:rva:{pc:x} 1" for pc in (site, peer)]
        if reverse:
            calls.reverse()
        replies = run(exe, path, calls + calls[::-1], mode="--session-compact")
        assert text(replies[0]) == text(replies[-1]) and text(replies[1]) == text(replies[-2]), replies
        return text(replies[1 if reverse else 0])

    # The target reads the old object, then updates it and returns
    # the pointer. All four GPRs and the fifth argument travel intact.
    receiver = "8b442428 0301 0302 4401c0 4401c8 894104 4889c8 c3"
    target = B(receiver)
    for reverse in (False, True):
        row = check(target, reverse=reverse)
        assert row == "sub_1000(entry.rcx,entry.rdx,entry.r8d,entry.r9d,entry.slot5.u32)", row
    wrong = [dict(outer=""), dict(outer="c744242007000000 41b902000000 41b803000000 4889d9"),
             dict(main="c744242809000000"), dict(first="4889cb b108"), dict(trailing="90"),
             dict(submit="8b442468 89442420"), dict(submit="8b442460 b001 89442420"),
             dict(submit="c744246004000000 8b442460 89442420"), dict(submit="8b442460 89442420 89442428"),
             dict(submit="8b442460 89442420 89542424"), dict(submit="8b442460 89442420 0f57c0")]
    for options in wrong:
        row = check(target, **options)
        assert "sub_1000(" not in row, (options, row)

    row = check(B(receiver.replace("0301", "90")))
    assert "sub_1000(" not in row, row

    # On one arm RCX survives only in a home across a call with a
    # frame address. The other arm forwards an intact register copy.
    # Both helpers can bypass their calls. Only the final load proves
    # that the first input is actually consumed as a pointer.
    def chain(body="8b4120 c3", restore="4c89d9", redirect="4c89d9", **options):
        head = B("4883ec38 4989cb 4c89c1 8b442460 0301 01d0 410301 85c07514 4c895c2440 488d542420")
        resume = B("4c8b5c2440 85c07408 " + restore)
        end = B("b807000000 4883c438 c3")
        helper = 0x1000 + ((len(head + resume + end) + 10 + 15) & ~15)
        tail = B("4883ec28 4989cb 4c89c1 85d27408 " + redirect)
        helpers = [tail + direct(0xe8, pc + len(tail), pc + 32) + B("4883c428 c3")
                   for pc in (helper, helper + 32)]
        helpers.extend([B(body), B("890a c3")])
        prefix = head + direct(0xe8, 0x1000 + len(head), helper + 80) + resume
        callee = prefix + direct(0xe8, 0x1000 + len(prefix), helper) + end
        return check(callee, helpers=helpers, first="4889cb 4189d2 4d89c2 4d89cb", **options)

    for reverse in (False, True):
        row = chain(reverse=reverse)
        assert row == "sub_1000(entry.rcx,entry.edx,entry.r8,entry.r9,entry.slot5.u32)", row
    for options in (dict(outer=""), dict(restore="4c89c1"), dict(redirect="4c89c1"),
                    dict(body="488d4120 c3"), dict(body="85d27403 8b4120 c3"),
                    dict(body="894108 8b4120 c3"), dict(body="b101 8b4120 c3"),
                    dict(body="89c9 8b4120 c3")):
        row = chain(**options)
        assert "sub_1000(" not in row, (options, row)


def helper_frontier(exe, path):
    # A local variable index stops the input transfer. The independent
    # byte projection still sees the return and any later stack inputs.
    # The final helper can leave one credit, exactly none, or be cut short.
    def check(last=470, before="", after="", *, single=False, reverse=False):
        setup = B("53 4883ec30 ff13 4889d9") + (b"" if single else B("4889fa"))
        caller = setup + bytes(5) + B("4883c430 5b c3")
        head = B("53 4883ec40 4889cb") + (b"" if single else B("4885db 4801d3")) + B(before)
        indexed = b"" if single else B("4889c2 8b448430")
        body = head + bytes(20) + indexed + B(after+" 4889d8 4883c440 5b c3")
        helpers = [B("90")*n + B("31c0 c3") for n in (470, 470, 470, last)]
        data, locs = program([B("c3"), body, caller, caller, *helpers])

        def call(pc, target):
            pos = pc - 0x1000 + 512
            data[pos:pos+5] = direct(0xe8, pc, target)

        for i, at in enumerate(locs[4:]):
            call(locs[1]+len(head)+5*i, at)
        for at in locs[2:4]:
            call(at+len(setup), locs[1])
        append_unwind(data, ["01000000", "01050200 0572 0130"] +
                      ["01050200 0552 0130"]*2 + ["01000000"]*4)
        path.write_bytes(data)
        jobs = [f"explain {at:x}" for at in locs[2:4]]
        if reverse:
            jobs.reverse()
        first, other, repeat = run(exe, path, jobs+jobs[:1], mode="--session-compact")
        a, b = text(first), text(other)
        assert a == text(repeat) and ("sub_1010(" in a) == ("sub_1010(" in b), (a, b)
        return a

    # The nonvolatile copy is first consumed at the return. The paid
    # suffix must run even when the last child depleted the shared work.
    assert "sub_1010(rbx)" in check(single=True)
    for n in (102, 103, 104, 470):
        assert "sub_1010(rbx,rdx=rdi)" in check(n, reverse=n % 2 != 0)
    for late in ("48035c2468", "488344246801", "f30f10442468", "0f3f"):
        assert "sub_1010(" not in check(after=late), late
    assert "sub_1010(" not in check(before="4c89442430", after="48035c2430")


def declared_home_test(exe, path):
    # The helper can alter RCX's home. Testing the original slot after
    # that call cannot substitute for an independent caller assignment.
    def call(test, save="894c2430", setup="b907000000 ba03000000", name="_ZN4Pill6insertEii"):
        body = B("4883ec28 " + save + " 85d2 488d4c2420 ff1500000100 " +
                 test + " b801000000 4883c428 c3")
        return pe_call(exe, path, [body], setup, names=[name], slots=(0x1040, 0x1000))

    for test in ("f644243002", "66837c243000", "807c243000"):
        assert "insert(7,edx=3)" in call(test), test
    for test in ("f644243102", "48837c243000", "804c243002", "f644243002 448b442450"):
        assert "insert(" not in call(test), test
    for opts in (dict(setup="ba03000000"), dict(save="884c2430"), dict(name="_ZN4Pill6insertEiz")):
        assert "insert(" not in call("f644243002", **opts), opts


def receiver_relays(exe, path):
    # A void declaration can still carry a receiver. The first helper
    # has a real child beyond the short scan. Its own unused inputs and
    # those of every other helper must not hide a distant consumer.
    frame, tail = B("4883ec28"), B("4883c428 c3")
    unwind = "01040100 04420000"
    reset, other = B("ff13"), B("ff5308")
    filler = B("90")*470 + B("31c0 c3")
    symbol = b"_ZN4Pill6insertEv\0"

    def aligned(body):
        return (len(body)+15) & ~15

    def check(groups, valid, late="31c0 c3"):
        body = frame
        child = frame + B("90")*512
        remote = 0x1030 + aligned(child + B("e800000000") + tail) + 3*aligned(filler)
        child += direct(0xe8, 0x1030+len(child), remote) + tail
        children = [child, filler, filler, filler]
        loc = 0x1030
        for helper in children:
            body += direct(0xe8, 0x1000+len(body), loc)
            loc += aligned(helper)
        body += B("b801000000") + tail
        assert 0x1000+aligned(body) == 0x1030 and loc == remote
        parts = [body, *children, B("90")*520+B(late)]
        jobs = []
        for setup in groups:
            begin = 0x1000 + sum(map(aligned, parts))
            code = FRAME[0] + setup
            pc = begin + len(code)
            parts.append(code + direct(0xe8, pc, 0x1000) + FRAME[2])
            jobs.append(f"explain call:rva:{pc:x} 1")
        data, entries = program(parts)
        append_unwind(data, [unwind]*2+["01000000"]*4+[FRAME[1]]*len(jobs))
        struct.pack_into("<I", data, 0x98+16, entries[6])
        struct.pack_into("<II", data, 0x8c, len(data), 1)
        data.extend(struct.pack("<IIIhHBBI", 0, 4, 0, 1, 0x20, 2, 0, 4+len(symbol)))
        data.extend(symbol)
        path.write_bytes(data)
        for order in (jobs, jobs[::-1]):
            rows = run(exe, path, order+order[:1], mode="--session-compact")
            assert text(rows[0]) == text(rows[-1]), rows
            values = [text(rows[order.index(job)]) for job in jobs]
            assert ["Pill::insert()" in line for line in values] == valid, (late, groups, values)

    # A tested pointer in only one arm can never become a witness.
    # Its presence requires two other independently closed owners.
    split = reset + fork(B("4c8b03 41803800 7401 90"), other)
    check([reset], [True])
    check([reset, other], [True, True])
    for late in ("4489c0 c3", "4489c8 c3", "8b442428 c3", "ffe0", "0f",
                 "4c89442418 488d4c2418 ff13 c3", "48894c2408 488d4c2408 ff13 c3"):
        check([reset, other], [False]*2, late)
    check([reset, split], [False, False])
    for reverse in (False, True):
        groups = [reset, other, split]
        if reverse:
            groups.reverse()
        check(groups, [g != split for g in groups])
        for late in ("8bc1 c3", "8bc2 c3", "4489c0 c3", "4489c8 c3", "660f7ed0 c3"):
            check(groups, [False]*3, late)
    # Real submissions veto even two matching owners. This includes
    # a high byte of the first slot and a setter after the last test.
    for setup in ("b101", "4989d8", "4889da 4885d2 7401 90", "4989d9 4d85c9 7401 90", "0f57c0", "88442427", "4889e3 884327",
                  "4c8b03 41803800 7401 90", "4c8b03 41803800 7401 90 4989f8"):
        check([other, reset+B(setup), reset], [False]*3, "31c0 c3")


def image_receivers(exe, path):
    # Each caller has its own register reset. The first callee can
    # still use an implicit receiver after the short inspection ends.
    reset, other = B("ff13"), B("ff5308")
    source = "4c8b15f9ffffff 498b02"
    owners = [reset, other, reset]

    def check(valid, *, groups=owners, before=source, after="", late="31c0 c3", tail=False, length=520):
        prefix = B("4883ec28 " + before)
        helper = B("90")*length + B(late)
        children = [helper]
        end = B(after+" 4883c428") + (B("e900000000") if tail else B("c3"))
        target = 0x1000 + ((len(prefix)+5+len(end)+15) & ~15)
        body = prefix + direct(0xe8, 0x1000+len(prefix), target)
        if tail:
            pc = 0x1000 + len(body) + len(end) - 5
            end = end[:-5] + direct(0xe9, pc, target+((len(helper)+15) & ~15))
            children.append(B("488b01 c3"))
        rows = view(exe, path, body+end, groups, children=children,
                    target_unwind="01040100 04420000", linkage="_ZN4Pill6insertEv")
        assert ["Pill::insert()" in row for row in rows] == valid, (before, after, late, rows)

    # A single scalar-producing helper supplies the unmodified RAX
    # across all exits. A possible overwrite of even AL kills it.
    check([True]*3)
    check([True]*3, before=source+" 85db 7404 41c60201")
    check([False], groups=owners[:1])
    for after in ("b008", "480f45c3", "4898"):
        check([False]*3, after=after)
    for before in ("488b03", "4c8b15f9ffffff 4c0f45d3 498b02",
                   source+" 85db 7405", source+" 85db 7403 488b06"):
        check([False]*3, before=before)
    for late in ("8bc1 c3", "8bc2 c3", "4489c0 c3", "4489c8 c3", "8b442428 c3", "c3"):
        check([False]*3, late=late)

    # A local RCX can be consumed by the helper before another local
    # RCX is passed to the tail. An inconclusive sibling never counts
    # towards the independent owners, or receives their answer.
    def local(valid, groups, late="488b01 c3", before=source+" 488b08"):
        check(valid, groups=groups, before=before, after="488b0df9ffffff", late=late, tail=True)

    mixed = reset + fork(B("488b0b 4885c9 7401 90"), other)
    for reverse in (False, True):
        groups = [*owners, mixed]
        if reverse:
            groups.reverse()
        local([g != mixed for g in groups], groups)
        for before in (source+" b001 488b08", "4c8b15ffffff7f 498b02 488b08", source+" 488b01 488b08"):
            local([False]*4, groups, before=before)
        for late in ("488b01 480302 c3", "488b01 490300 c3", "488b01 490301 c3"):
            local([False]*4, groups, late=late)
        for setup in ("4889d9", "b101", "4989d9", "0f57c0", "88442423"):
            local([False]*4, [reset+B(setup) if g == mixed else g for g in groups])

    # The same potential high inputs survive a full local RCX even
    # when the direct path bypasses the sibling projection. Both
    # proof paths must cover reads beyond the short helper scan.
    for before, tail in (("488b03 488b08", True), (source+" 488b08", False)):
        suffix = "488b0df9ffffff" if tail else "488b03"

        def declared(valid, late, length=520):
            check([valid]*2, groups=owners[:2], before=before, after=suffix,
                  late=late, tail=tail, length=length)

        declared(True, "488b01 c3")
        declared(True, "488b01 c3", 2045)  # One entry step remains.
        declared(False, "488b01 c3", 2046)
        for late in ("488b01 480302 c3", "488b01 490300 c3", "488b01 490301 c3",
                     "488b01 f20f58ca c3", "488b01 4803442428 c3", "0f"):
            declared(False, late)
        for late in ("488b01 c3", "488b01 490301 c3"):
            declared(False, late, 2048)


def deferred_consumers(exe, path):
    # The caller has already visited six helpers before the relay.
    # The remaining argument moves from EDX to R8D to R9D. A consumer
    # must receive those same bytes. Cycles and moves cannot supply it.
    pre, unwind, post = FRAME

    def check(terminal, expected, change="", recursive=False, *, relay_slot=None,
              fmt=None, writable=False, cursor="70"):
        parts, headers = [], []
        pos = 0x1000

        def add(prefix, dest=0, suffix=b"", header="01000000"):
            nonlocal pos
            start = pos
            call = b"" if not dest else direct(0xe8, pos+len(prefix), dest)
            parts.append(prefix + call + suffix)
            headers.append(header)
            pos += (len(parts[-1])+15) & ~15
            return start

        if fmt is None:
            dest = add(B("89c8 " + terminal + " c3"))
        else:
            # The first variadic word belongs to the outer call. A
            # separate wrapper submits the cursor to the CRT in #5.
            send = pre + B("4c89442420 4989d0 4889ca 31c9 4531c9 " + terminal)
            send += B("ff15") + struct.pack("<i", 0x2160-pos-len(send)-6)
            sink = add(send + post, header=unwind)
            args = pre + B("4c894c2468 4c8d4424" + cursor + " 488b542468")
            dest = add(args, sink, post, unwind)
        wide = relay_slot is not None
        bridge = pre + (B("90")*144 if wide else b"") + B((relay_slot if wide else "4589c1 4531c0 ") + change)
        if fmt is not None:
            bridge += B("4c8d0d") + struct.pack("<i", 0x20e0-pos-len(bridge)-7)
        if recursive:
            branch = B("85d2 7409 ffca")
            branch += direct(0xe8, pos+len(pre)+len(branch), pos) + B("eb") + bytes([len(bridge)-len(pre)+5])
            bridge = pre + branch + bridge[len(pre):]
        relay = add(bridge, dest, post, unwind)
        leaves = [add(B("31c0 c3")) for _ in range(6)]
        source = B("5356 4883ec28 4889cb " + ("4885c9 4889d6" if wide else "89d6"))
        for target in leaves:
            source += direct(0xe8, pos+len(source), target)
        source += B("4889d9 31d2 " + ("4989f0" if wide else "4189f0"))
        root = add(source, relay, B("4883c428 5e5b c3"), "01060300 06420260 01300000")
        jobs = []
        for k in (7, 9):
            move = B("488b53")+bytes([k]) if wide else B("ba")+struct.pack("<I", k)
            prefix = pre + B("b902000000") + move
            pc = add(prefix, root, post, unwind) + len(prefix)
            jobs.append(f"explain call:rva:{pc:x} 1")
        data, starts = program(parts)
        struct.pack_into("<I", data, 0x98+16, starts[-1])
        append_unwind(data, headers)
        if fmt is not None:
            section = 0x98+240+40
            assert struct.unpack_from("<I", data, section+16)[0] <= 0xe0
            add_crt_import(data, "ucrtbase.dll", "__stdio_common_vfprintf", writable=writable)
            raw = struct.unpack_from("<I", data, section+20)[0]
            encoded = (fmt+"\0").encode("ascii")
            assert len(encoded) <= 0x20
            data[raw+0xe0:raw+0xe0+len(encoded)] = encoded
        path.write_bytes(data)
        for order in (jobs, jobs[::-1]):
            rows = list(map(text, run(exe, path, order+order[:1], mode="--session-compact")))
            assert rows[0] == rows[-1]
            for row in rows:
                assert ("sub_" in row) == expected and ("rdx=" if wide else "edx=") in row, (
                    terminal, relay_slot, change, recursive, row)

    for recursive in (False, True):
        check("4401c8", True, recursive=recursive)
        check("4401c8", False, "4531c9", recursive)
        check("4589ca 4531d2 4401d0", False, recursive=recursive)
        check("450fb6c9 4401c8", True, recursive=recursive)

    # A register passed through its home to a stack position is an
    # input only when a real operation consumes the reloaded word.
    use = "4c8b542428 410302"
    saved = "4c89442460 4531c0 "
    submit = "4c8b542460 4c89542420 4531d2 "
    bridge = saved + submit
    check(use, True, relay_slot=bridge)
    check(use, True, "c644241f00 c644242800", relay_slot=bridge)
    check(use, True, relay_slot="4c89442420 4531c0 ")
    check("4c8b542428", False, relay_slot=bridge)
    check("4c8b542428 4531d2 410302", False, relay_slot=bridge)
    check("4c8b542430 410302", False, relay_slot=bridge)
    for offset in ("20", "27", "25"):
        check(use, False, f"c64424{offset}00", relay_slot=bridge)
    check(use, False, relay_slot=saved + "c644246700 " + submit)
    check(use, False, relay_slot=saved + "448b542460 4c89542420 4531d2 ")

    check("", True, relay_slot=bridge, fmt="field=%% %s")
    check("", True, relay_slot=bridge, fmt="%p")
    check("", False, relay_slot=bridge, fmt="%p", writable=True)
    for fmt in ("%%s", "%f", "%d", "%*s", "%q"):
        check("", False, relay_slot=bridge, fmt=fmt)
    for wrong in ("68", "71", "78"):
        check("", False, relay_slot=bridge, fmt="%s", cursor=wrong)
    check("c644242300", False, relay_slot=bridge, fmt="%s")
    check("4531c0", False, relay_slot=bridge, fmt="%s")
    check("", False, "c644242400", relay_slot=bridge, fmt="%s")


def formatted_homes(exe, path):
    pre, unwind, post = FRAME
    def check(symbol="__stdio_common_vsprintf", fmt="key=%% %s", *, provider="ucrtbase.dll",
              before="", after="", slot="68", spill=True, writable=False, wide=False):
        # A saved R9 reaches a CRT argument list, through a private
        # spill and a separate helper or as a register. Neither the
        # store to its own home nor a same-named routine suffices.
        bodies, headers, pos = [], [], 0x1000
        def add(data, header="01000000"):
            nonlocal pos
            start = pos
            bodies.append(data)
            headers.append(header)
            pos += (len(data)+15) & ~15
            return start
        leaves = [add(B("31c0 c3")) for _ in range(6)]
        code = B("56 4883ec40 4c89c6 4c894c2468 "+before)
        if spill:
            code += B("488d4424"+slot+" 4889442438")
            code += direct(0xe8, pos+len(code), leaves[0])
            code += B("488b442438 4889442428 4989f1 "+after)
        else:
            code += B("488d5424"+slot+" 4c89c1 "+after)
        code += B("ff15")+struct.pack("<i", 0x2160-pos-len(code)-6)
        bridge = add(code+B("4883c440 5ec3"), "01050200 05720160")
        code = B("5356 4883ec28 4889cb 4889d6 488b01")
        for f in leaves:
            code += direct(0xe8, pos+len(code), f)
        code += B("4889d9 31d2 4989f1 4c8d05")
        code += struct.pack("<i", 0x20c0-pos-len(code)-4)
        code += direct(0xe8, pos+len(code), bridge)
        root = add(code+B("4883c428 5e5b c3"), "01060300 06420260 01300000")
        jobs = []
        for bank in ("4889d9 4889fa", "4889f9 4889da"):
            code = pre+B(bank)
            site = pos+len(code)
            add(code+direct(0xe8,site,root)+post, unwind)
            jobs.append(f"explain call:rva:{site:x} 1")
        data, starts = program(bodies)
        struct.pack_into("<I", data, 0x98+16, starts[-1])
        append_unwind(data, headers)
        add_crt_import(data, provider, symbol, writable=writable)
        raw = struct.unpack_from("<I", data, 0x98+240+40+20)[0]
        encoded = (fmt+"\0").encode("utf-16le" if wide else "ascii")
        data[raw+0xc0:raw+0xc0+len(encoded)] = encoded
        path.write_bytes(data)
        rows = list(map(text, run(exe, path, jobs+jobs[::-1], mode="--session-compact")))
        assert rows == rows[::-1], rows
        return rows

    for name, spill, wide in (("__stdio_common_vsprintf", True, False),
                              ("__stdio_common_vswprintf", True, True),
                              ("vprintf", False, False)):
        for expected, options in (
                (True, {}), (True, {"fmt":"width: %08I64x"}),
                (False, {"fmt":"%%s"}), (False, {"fmt":"%.3f"}),
                (False, {"fmt":"%q"}), (False, {"writable":True}),
                (False, {"provider":"unrelated.dll"}), (False, {"slot":"60"}),
                (False, {"before":"c644246b00"}),
                (False, {"after":"4531c9" if spill else "31c9"}),
                (False, {"after":"c644242c00" if spill else "31d2"})):
            for row in check(name, spill=spill, wide=wide, **options):
                assert ("sub_" in row)==expected and "rdx=" in row, (name, options, row)


def helper_limits(exe, path):
    # Both wrappers save and restore RCX and RDX. The second wrapper
    # spends either its target allowance or its instruction allowance
    # on leaf calls before reaching the same table. Only the table arms
    # can consume EDX. The default path reads ECX alone.
    def check(count, delay, action, consumes, complete=False):
        pre, unwind, post = FRAME
        chunks, headers = [], []
        off = 0x1000

        def add(body, header="01000000"):
            nonlocal off
            entry = off
            chunks.append(body)
            headers.append(header)
            off += (len(body)+15) & ~15
            return entry

        table = 0x2000+12*(5+count)
        body = bytearray(b"\xcc"*512)
        head = B("83f903 773b 89c8 4c8d1d")
        head += struct.pack("<i", table-0x1000-len(head)-4)+B("49630483 4c01d8 ffe0")
        body[:len(head)] = head
        body[0x40:0x43] = B("89c8 c3")
        for at in (0x50, 0x60, 0x70):
            body[at:at+5] = direct(0xe9, 0x1000+at, 0x1080)
        arm = B("90")*(2 if complete else 140)+B(action)
        body[0x80:0x80+len(arm)] = arm
        target = add(body)
        leaves = [add(B("90")*delay+B("b801000000 c3")) for _ in range(count)]

        def wrapper(calls):
            code = B("5356 4883ec28 4889cb 4889d6")
            for child in calls:
                code += direct(0xe8, off+len(code), child)
            code += B("4889d9 4889f2")
            entry = add(code+direct(0xe8, off+len(code), target)+B("4883c428 5e5bc3"), "01060300 06420260 01300000")
            setup = pre+B("b902000000 ba07000000")
            site = off+len(setup)
            add(setup+direct(0xe8, site, entry)+post, unwind)
            return f"explain call:rva:{site:x} 1"

        jobs = [wrapper([]), wrapper(leaves)]
        data, entries = program(chunks)
        struct.pack_into("<I", data, 0x98+16, entries[-1])
        data += struct.pack("<4i", *(dest-table for dest in (0x1040, 0x1050, 0x1060, 0x1070)))
        struct.pack_into("<III", data, 0x98+240+48, table-0x2000+16, 0x2000, table-0x2000+16)
        append_unwind(data, headers)
        path.write_bytes(data)
        for order in (jobs, jobs[::-1]):
            rows = list(map(text, run(exe, path, order+order[:1], mode="--session-compact")))
            assert rows[0] == rows[-1]
            for query, row in zip(order, rows):
                # Either wrapper must prove the actual operand. A
                # short child walk can now use a paid entry-use replay.
                assert ("sub_" in row) == consumes and "edx=7" in row, (count, action, query, row)

    for count, delay in ((6, 0), (3, 470)):
        check(count, delay, "89c8 c3", False)
        check(count, delay, "89c8 31d2 01d0 c3", False)
        check(count, delay, "89c8 4189d2 4531d2 4401d0 c3", False)
        check(count, delay, "89c8 4189d2 31d2 4401d0 c3", True)
        check(count, delay, "89c8 01d0 c3", True)
        check(count, delay, "89c8 01d0 c3", True, complete=True)


def bounded_object(exe, path):
    # Divergent ordinary paths exceed the two walks. Both already
    # observed the field read and overwrites of all later GPRs.
    # Reuse one target across positive and competing callers.
    pre, unwind, post = FRAME
    arm = B("85c0 7503 31c0 c3")
    for i, copy in enumerate(("4889ca", "4989c8", "4989c9", "4989ca", "4989cb")):
        arm += B("a9") + struct.pack("<I", 1 << i) + B("7403" + copy)
    rest = "4531c0 4531c9 0f57c0 0f57c9 0f57d2 0f57db"
    zero = "31d2" + rest
    branch = "85ff 7501 90"
    put = "4889d9"

    def check(setup, tail, sites):
        chunks = [B(setup) + arm + B("90")*260 + B(tail + "c3")]
        jobs = []
        entry = 0x1000 + ((len(chunks[0])+15) & ~15)
        for writes, expected in sites:
            head = pre + B(writes)
            pc = entry + len(head)
            chunks.append(head + direct(0xe8, pc, 0x1000) + B("83f801") + post)
            jobs.append((f"explain call:rva:{pc:x} 1", expected))
            entry += (len(chunks[-1])+15) & ~15
        data, entries = program(chunks)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        append_unwind(data, ["01000000"] + [unwind]*len(sites))
        path.write_bytes(data)
        for order in (jobs, jobs[::-1]):
            queries = [q for q, expected in order]
            rows = list(map(text, run(exe, path, queries + queries[:1], mode="--session-compact")))
            assert rows[0] == rows[-1]
            for row, (query, expected) in zip(rows, order):
                assert ("sub_1000(" in row) == expected, (query, row, expected)

    check("8b01" + zero, "31c0", (
        (branch + put, True),
        (branch + "89d9", False),
        ("85ff 7503" + put, False),
        (branch + "ba04000000" + put + "85d2", False),
        ("85ff 7404 f30f10cb" + put, False),
        ("85ff 7508 c7442420 04000000" + put, False),
        (branch + "488d442420 c70004000000" + put, False),
        ("85ff 740b 488d442420 c70004000000" + put, False),
        ("85ff 740b 488d442418 c70004000000" + put, True),
    ))
    check("8b01 31d2 4989d2" + rest, "31c0", [(branch + put, True)])
    # A path copies RDX before its first overwrite. Exchange the
    # arms to check that one clean predecessor is insufficient.
    for setup, tail in (("8b01 85c0 7503 4989d2 4531d2" + zero, "31c0"),
                        ("8b01 85c0 7403 4989d2 4531d2" + zero, "31c0"),
                        ("89c8" + zero, "31c0"),
                        ("8b01" + zero, "03442428"),
                        ("8b01 88c2" + rest, "01d0")):
        check(setup, tail, [(branch + put, False)])


def body_cache_orders(exe, path):
    # The same helper is reached as a nested transfer and as a direct
    # entry. A shorter credit still owes the entire prefix. Displace
    # every resident graph before using the first helper a second time.
    frame, unwind, suffix = FRAME
    chunks, jobs, headers = [], [], []
    next_ip = 0x1000

    def add(body, header):
        nonlocal next_ip
        entry = next_ip
        chunks.append(body)
        headers.append(header)
        next_ip += (len(body)+15) & ~15
        return entry

    def caller(helper, prepare):
        head = frame + prepare
        pc = next_ip + len(head)
        entry = add(head + direct(0xe8, pc, helper) + suffix, unwind)
        jobs.append(f"explain call:rva:{pc:x} 1")
        return entry

    expected = {}
    sizes = (190, 191, 192, 193, 254, 255, 256, 479, 480, 481, 511, 512, 513)
    for i, size in enumerate(sizes+sizes):
        extra = i >= len(sizes)
        code = B("89c8") + B("90")*(size-3) + B("4401c0 c3") if extra else B("90")*(size-2) + B("89c8 c3")
        callee = add(code, "01000000")
        proxy = caller(callee, b"")
        caller(proxy, B("b907000000"))
        caller(callee, B("b909000000"))
        expected[jobs[-1]] = None if extra else f"sub_{callee:x}(9)"
        if extra or size <= 480:
            expected[jobs[-2]] = None if extra else f"sub_{proxy:x}(7)"
        # A second parent reaches this child after a different number
        # of steps. A warm negative probe must still owe the same checks.
        if size in (191, 193, 479, 481):
            peer = caller(callee, B("90")*23)
            caller(peer, B("b90b000000"))
            if extra or size <= 480:
                expected[jobs[-1]] = None if extra else f"sub_{peer:x}(11)"
    data, entries = program(chunks)
    struct.pack_into("<I", data, 0x98+16, entries[2])
    append_unwind(data, headers)
    path.write_bytes(data)
    baseline = None
    for order in (jobs, jobs[::-1], jobs[1::3]+jobs[2::3]+jobs[::3]):
        rows = run(exe, path, order+order[:1], mode="--session-compact")
        assert text(rows[0]) == text(rows[-1])
        by_site = dict(zip(order, map(text, rows[:-1])))
        if baseline is None:
            baseline = by_site
        assert by_site == baseline
        for job, wanted in expected.items():
            row = by_site[job]
            assert (row.startswith("call +") if wanted is None else row == wanted), (job, row)


def residual_flags(exe, path):
    # OR combines two byte predicates through EAX and R9D. MOVZX drops
    # the stale data but leaves ZF and SF for a later memory operation.
    head = B("85c9 410f95c1 85d2 0f94c0 4409c8")
    setup = B("89d9 ba04000000 4989f0")
    for gap, closed in (("0fb6c0", True), ("0fb6c0"+" 89c0"*8, True),
                        ("0fb6c0"+" 89c0"*9, False),   # beyond the ten-step suffix
                        ("0fb6c0 0f95c1 41884804", False),  # flags still read
                        ("", False), ("89c1 0fb6c0 418908", False)):  # data escapes
        row, extra = view(exe, path, head+B(gap+" 410900 c3"), [setup, setup+B("41b901000000")])
        assert ("sub_1000(ebx,edx=4,rsi)" in row) == closed, (gap, row)
        assert "sub_1000(" not in extra, (gap, extra)


def sibling_limits(exe, path):
    frame, leave = B("4883ec28"), B("4883c428 c3")
    stop = frame+B("ff15")+struct.pack("<i", 0x2160-0x1000-10)+B("cc")

    def ask(side):
        caller = frame+B("b911000000 85ff 75")+bytes([len(side)])+side
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000)+leave
        data, offsets = program([stop, caller])
        assert offsets == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        add_crt_import(data, "ucrtbase.dll", "abort")
        data[0x480:0x488] = B("01040100 04420000")
        for i in (0, 1):
            struct.pack_into("<I", data, 0x408 + 12*i, 0x2080)
        path.write_bytes(data)
        point = f"explain call:rva:{pc:x} 1"
        one, full, again = map(text, run(exe, path, [point, "explain 1010 128", point],
                                         mode="--session-compact"))
        assert one == again and ("sub_1000()" in one) == ("sub_1000()" in full), (one, full, again)
        return "sub_1000()" in one

    def forks(n, repeats=0):
        tests = bytearray()
        for i in range(n+repeats):
            to = 5*(n+repeats)+2+2*max(i-repeats, 0)
            tests += B("83f8")+bytes((i, 0x74, to-len(tests)-5))
        return bytes(tests)+B("ebfe")*n+leave

    # The first arm uses 40 steps. A self-loop can spend the rest of this
    # allowance without starving one saved successor's 20-step walk.
    for pad in (0, 38, 39):
        assert ask(B("90")*pad+leave) == (pad <= 38), pad
    for pad in (0, 18, 19):
        assert ask(B("85d2 7502 ebfe")+B("90")*pad+leave) == (pad <= 18), pad
    # The primary start counts once, as does each distinct successor.
    # Repeated destinations cannot push an affordable witness off the list.
    for n, repeats in ((11, 0), (12, 0), (11, 3), (12, 2)):
        assert ask(forks(n, repeats)) == (n <= 11), (n, repeats)


def peer_windows(exe, path):
    frame = B("4881ec88010000")
    leave = B("4881c488010000 c3")
    args = FIFTH+REGS
    longer = B("c744242809000000")+args
    leaf = B("8b442428 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3")

    def probe(groups, padding=0, embedded=0, large=False):
        # A MOVABS immediate can contain an E8/rel32 byte match. It
        # consumes sampling credit, but never provides a verified site.
        def hidden_calls(start, count):
            body = bytearray()
            for _ in range(count):
                body += B("48b8")+direct(0xe8, start+len(body)+2, 0x1000)+bytes(3)
            return body

        parts = [leaf+hidden_calls(0x1000+len(leaf), padding)]
        commands = []
        for group, hidden in [(args, False), *groups]:
            start = 0x1000+sum((len(b)+15)//16*16 for b in parts)
            setup = frame
            if commands:
                if large:
                    setup += B("6690")*2040
                setup += hidden_calls(start+len(setup), embedded)
            setup += group
            if hidden:
                setup += B("48b8")
            pc = start+len(setup)
            parts.append(setup+direct(0xe8, pc, 0x1000)+(bytes(3) if hidden else b"")+leave)
            commands.append(f"explain {start:x} 128")
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        replies = []
        for order in (commands, commands[::-1]):
            result = run(exe, path, [*order, commands[0]], mode="--session-compact")
            replies.append(text(result[-1]))
        assert replies[0] == replies[1], replies
        return "sub_1000(" in replies[0]

    real, fake = (args, False), (args, True)
    assert probe([(FIFTH+b"\x90"*27+REGS, False)])
    assert not probe([(FIFTH+b"\x90"*28+REGS, False)])
    assert not probe([(FIFTH+B("ff13")+REGS, False)])
    assert not probe([fake])
    for order in ([real, (longer, True)], [(longer, True), real]):
        assert probe(order)
    assert not probe([real, (longer, False)])
    assert not probe([(longer, False), real])

    # The selected caller consumes one ordinary site, one owner and
    # one candidate. Large callers have their own 24-site allowance.
    for n in (0, 1):
        assert probe([real], padding=254+n) == (n == 0)
        assert probe([real], embedded=46+n) == (n == 0)
        assert probe([real], embedded=23+n, large=True) == (n == 0)
        assert probe([fake]*(10+n)+[real]) == (n == 0)


def peer_setup_limits(exe, path):
    # Three physical setters and nine tests exactly fill the 12-row
    # prefix. The outer owner cannot establish an unseen third input.
    leaf = B("488b01 480302 c3")
    before = B("575653 4883ec20 4889ce 4889d7")
    after = B("0f57c0 480306 4883c420 5b5e5f c3")
    setup = B("4883ec38 4d89f8 4c89ea 4889d9")
    end = B("4883c438 c3")
    for n in (9, 10):
        parts = [B("c3"), leaf, before+direct(0xe8, 0x1020+len(before), 0x1010)+after]
        for target in (0x1010, 0x1020):
            prefix = setup+(B("85c0")*n if target == 0x1010 else b"")
            p = 0x1000+sum((len(b)+15)//16*16 for b in parts)
            parts.append(prefix+direct(0xe8, p+len(prefix), target)+end)
        data, entries = program(parts)
        assert entries[2] == 0x1020
        path.write_bytes(data)
        case = "explain 1020 64"
        other = f"explain {entries[-1]:x} 64"
        a, _, c = map(text, run(exe, path, [case, other, case]))
        assert a == c and ("sub_1010(rcx,rdx,r8)" in a) == (n == 9), (n, a, c)

    # The reload plus six NOPs and XOR fit the eight-row local proof.
    target = B("488b01 4803c2 4401c0 85ff 7404 4889c8c3 31c0c3")
    reload = B("48894c2420 85ff 7401 9090 488b4c2420")
    full = B("4889d9 4889fa 41b803000000")
    for n in (6, 7):
        group = reload+b"\x90"*n+B("4531c0")
        row = view(exe, path, target, [group, full, full])[0]
        assert ("sub_1000(" in row) == (n == 6), (n, row)


def opaque_update(exe, path):
    # A returning call separates preparations. The second call produces
    # a consumed constant and has no register or stack input.
    start = B("4154 4883ec40 4c8b21 488d4c2430")
    end = B("4189442408 4883c440 415c c3")
    opaque, slot, store = B("4d8b1424"), B("4c8d542420"), B("418902")
    spill = B("4c89542438 4c8b542438")
    partial = B("c644242301")
    prior = fork(B("4889da"))
    cases = [
        (True, b"", opaque+store),
        (True, partial, opaque+store),           # completed earlier window
        (True, b"", opaque+store+B("41bb02000000 41ffcb 75fb")),
        (False, b"", slot+store),
        (False, b"", slot+B("6641c742ff0100")),  # straddles first byte
        (False, b"", slot+spill+store),
        (False, b"", fork(slot, opaque)+store),
        (False, b"", fork(opaque, slot)+spill+store),
        (False, b"", slot+B("4d891424")+opaque+store),  # object relays address
        (False, b"", opaque+B("4c8d5c2420 85c0 4d0f44d3")+store),
        (False, b"", partial+opaque+store),
        (False, b"", opaque+store+partial),
        (False, b"", fork(partial)+opaque+store),
        (False, b"", opaque+store+B("b901000000")),
        (False, b"", B("660fefc0")+opaque+store),
        (False, B("4889da"), opaque+store),      # RDX preserved
        (False, prior+fork(B("90")), opaque+store),
        (False, prior+B("85d2 7500"), opaque+store),
        (False, B("85ff 7405"), opaque+store),   # one arm bypasses the reset
    ]
    bodies = [B("b82a000000 c3"), B("31c9 31c0 c3")]
    pc, sites = 0x1020, []
    for expected, before, after in cases:
        head = start+before
        head += direct(0xe8, pc+len(head), 0x1010)+after
        site = pc+len(head)
        sites.append(f"explain call:rva:{site:x} 1")
        body = head+direct(0xe8, site, 0x1000)+end
        bodies.append(body)
        pc += (len(body)+15)&~15
    data, entries = program(bodies)
    append_unwind(data, ["01000000"]*2 + ["01060200 0672 02c0"]*len(cases))
    struct.pack_into("<I", data, 0x98+16, entries[2])
    path.write_bytes(data)
    for mode, commands in (("--session", sites), ("--session-compact", sites[::-1])):
        rows = dict(zip(commands, map(text, run(exe, path, commands, mode=mode))))
        for case, query in zip(cases, sites):
            assert ("sub_1000()" in rows[query]) == case[0], (case, query, rows[query])


def passed_cell(exe, path):
    # The helper receives an address inside the new frame. Depending on
    # the caller it can touch exactly the first or last byte of the fifth
    # input. Preserve the independent site posting the adjacent address.
    start, unwind, end = FRAME
    bare = "01000000"
    for kind in ("byte", "end", "cross", "copy", "fourth", "tail", "nested", "twice", "gap", "prior"):
        code = {"byte": "c6415041", "end": "c6415341", "cross": "66c7414f4141",
                "copy": "4889ca c7425041000000", "fourth": "4c89c9 48c7415000000000",
                "gap": "c6414f41 c6415441"}.get(kind, "c7415041000000")
        parts = [B(code+" 31c0 c3")]
        target = 0x1000
        frames = [bare]
        if kind in ("tail", "nested"):
            target = 0x1010
            if kind == "tail":
                parts.append(direct(0xe9, target, 0x1000))
                frames.append(bare)
            else:
                parts.append(start+direct(0xe8, target+len(start), 0x1000)+end)
                frames.append(unwind)
        sites = []
        for offset in (37, 32):
            pc = 0x1000 + sum((len(p)+15)&~15 for p in parts)
            head = start+B("8b01 03c2 4401c0 4401c8")
            if kind == "prior":
                head += B("03442470 89442438")
            if kind == "twice":
                head += B("488d4c2425")
                head += direct(0xe8, pc+len(head), target)
            head += B("4c8d4c24" if kind == "fourth" else "488d4c24")+bytes([offset])
            parts.append(head+direct(0xe8, pc+len(head), target)+B("03442470")+end)
            site = pc+((len(parts[-1])+15)&~15)+len(start+FIFTH+REGS)
            sites.append(site)
            parts.append(start+FIFTH+REGS+direct(0xe8, site, pc)+end)
        data, entries = program(parts+[B("31c0 c3")])
        struct.pack_into("<I", data, 0x98+16, entries[-1])
        append_unwind(data, frames+[unwind]*4+[bare])
        path.write_bytes(data)
        for step in (1, -1):
            mode = "--session-compact" if step == 1 else "--session"
            cmds = [f"explain call:rva:{ip:x} 1" for ip in sites[::step]]
            rows = list(map(text, run(exe, path, cmds+cmds[::-1], mode=mode)))
            assert rows == rows[::-1], rows
            clear, hit = rows[:2][::step]
            assert clear.startswith("sub_") and clear.endswith("mem32[rsp+32]=7)"), (kind, clear)
            if kind in ("prior", "gap"):
                assert hit.startswith("sub_") and hit.endswith("mem32[rsp+32]=7)"), (kind, hit)
            else:
                assert hit.startswith("call +") and "sub_" not in hit, (kind, hit)


def recursive_entry(exe, path):
    opaque_update(exe, path)
    passed_cell(exe, path)
    setup = FIFTH + REGS
    passed = B("8b442470 89442420")
    start, unwind, end = FRAME

    def case(*, group=setup, other=b"", outer=passed, extra=b"", reverse=False,
             reads=B("8b442470 0301 03c2 4401c0 4401c8"), base=True, helper=None):
        body = start + reads
        if base:
            body += B("85c0 75") + bytes([2 + len(end)]) + B("31c0") + end
        body += B("4889442430")
        sites = []
        for arm in ([group, other] if other else [group]):
            body += arm
            sites.append(0x1000 + len(body))
            body += direct(0xe8, sites[-1], 0x1000)
        parts = [body + B("03442430") + end]
        calls = []
        for prefix in [outer] + ([extra] if extra else []):
            pc = 0x1000 + sum((len(p) + 15) & ~15 for p in parts) + len(start + prefix)
            calls.append(pc)
            parts.append(start + prefix + direct(0xe8, pc, 0x1000) + end)
        if helper:
            target = 0x1000 + sum((len(p) + 15) & ~15 for p in parts)
            pos = parts[0].index(B("e800000000"))
            parts[0] = parts[0][:pos] + direct(0xe8, 0x1000+pos, target) + parts[0][pos+5:]
            parts.append(helper)
        data, entries = program(parts + [B("31c0 c3")])
        struct.pack_into("<I", data, 0x98 + 16, entries[-1])
        append_unwind(data, [unwind]*(1+len(calls)) + ["01000000"]*(1+bool(helper)))
        path.write_bytes(data)
        commands = [f"explain call:rva:{pc:x} 1" for pc in calls + sites]
        if reverse:
            commands.reverse()
        rows = list(map(text, run(exe, path, commands + commands[::-1], mode="--session-compact")))
        assert rows == rows[::-1], rows
        return rows[len(commands)-1 if reverse else 0]

    # An internal save above a gap does not extend an ordinary
    # five-input target. Require real uses at entry and every self edge
    # to provide its own bank. The outside caller may keep its original
    # registers on all predecessors, or set RCX on its own.
    expected = "sub_1000(entry.rcx,entry.edx,entry.r8d,entry.r9d,entry.slot5.u32)"
    longer = B("c744242809000000") + setup
    for reverse in (False, True):
        assert case(reverse=reverse) == case(other=setup, reverse=reverse) == expected
        assert case(outer=setup, reverse=reverse) == "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)"
        assert case(outer=B("4889d9")+passed, reverse=reverse) == expected.replace("entry.rcx", "rbx")
        for change in (dict(base=False), dict(group=REGS, other=setup), dict(other=REGS),
                       dict(group=longer), dict(other=longer), dict(extra=longer),
                       dict(group=setup+B("660f6ed0")), dict(other=setup+B("89442421")),
                       dict(group=FIFTH+REGS[:-6]), dict(group=B("88442420")+REGS),
                       dict(outer=B("ff13")+passed), dict(outer=passed+B("b101")),
                       dict(outer=passed+fork(B("89442420"))), dict(outer=fork(passed)),
                       dict(outer=fork(B("31d2"))+passed), dict(outer=passed+B("488d4c2420")),
                       dict(reads=B("8b442470 0301 03c2 4401c0")),
                       dict(reads=B("8b442470 0301 03c2 4401c0 4401c8 03442478"))):
            row = case(**change, reverse=reverse)
            assert "sub_1000(" not in row, (change, row)

        # The helper receives rsp+32 and writes +80, which overlaps
        # the original fifth input. A later load cannot witness that
        # input, even with a complete fresh group at the caller.
        bank = B("8b01 03c2 4401c0 4401c8")
        packet = B("488d4c2420 e800000000 03442470")
        helper = B("c7415007000000 31c0 c3")
        for change in (dict(reads=bank+packet, helper=helper),
                       dict(reads=bank+B("448b542470 4489542430")),
                       dict(reads=bank+B("448b542470"), group=B("4489542420")+REGS),
                       dict(reads=bank+B("8b442470 b000 01d0")),
                       dict(reads=bank+B("8b442470 85d2 7404 b000 eb02 b400 01d0")),
                       dict(reads=bank+B("8b442470 0f45c2 01d0")),
                       dict(reads=bank+B("8b442470 a9ff000000 89c8")),
                       dict(reads=bank+B("8b442470 39c0 89c8"))):
            for outer in (passed, setup):
                row = case(**change, reverse=reverse, outer=outer)
                assert "sub_1000(" not in row, (change, row)
        # An actual early use is independent of a later reload. A
        # register captured before a possible aliasing write stays live.
        assert case(reads=bank+B("03442470")+packet, helper=helper, reverse=reverse) == expected
        assert case(reads=bank+B("448b542470 8903 4401d0"), reverse=reverse) == expected


def recursive_reset(exe, path):
    end = B("4883c438")
    info = "01040100 04620000"
    prefix = B("4883ec38 4889d0 4589c1 4801c8 7405") + end + B("c3") + B("90")*512
    prefix += B("48894c2428 4489442430 4585c9")
    setters = B("4889c2 448b442430 488b4c2428")

    def check(n, before=b""):
        first = 0x1000 + len(prefix) + len(before) + 6
        bank = B("90")*n + setters
        block = first + 5 + len(bank)
        helper = (block+5+len(end)+5+15) & ~15
        arm = direct(0xe8, first, helper) + bank + direct(0xe8, block, 0x1000)
        target = prefix + before + B("0f84") + struct.pack("<I", len(arm)) + arm + end
        target += direct(0xe9, 0x1000+len(target), helper+16)
        tail = B("4883ec38 4c89442450 4c894c2458 4c8d4c2450 4c894c2428")
        tail += direct(0xe8, helper+16+len(tail), helper) + end + B("c3")
        groups = [REGS[:8]+fork(B("90"))+REGS[8:14], REGS[:14], REGS[8:14]]
        rows = chain_view(exe, path, [(target, info), (B("31c0 c3"), "01000000"), (tail, info)], groups)
        return ["sub_1000(" in row for row in rows]
    # The preceding CALL costs one step after the three setters.
    # A branch bypassing that CALL cannot share its reset.
    assert check(188) == [True]*3
    assert check(189) == check(185, B("740b")) == [False]*3


def receiver_origins(exe, path):
    from test_native_dispatch_targets import forwarded_image
    from test_sys_class_views import virtual_elf, virtual_pe

    def check(data, expected, label, project="", entry=0x1000):
        path.write_bytes(data)
        query = f"explain {entry:x} 96"
        first, refs, last = run(exe, path, [query, "xref 1080", query], project)
        assert first == last and not text(refs), (label, first, refs, last)
        assert ("=> +0x1080" in text(first)) == expected, (label, first)

    field = B("488b4918 488b01 ff6008")
    for image, tail in ((forwarded_image, field), (virtual_pe, B("488b01 48634004 4801c1 488b01 ff6008")),
                        (virtual_elf, B("488b07 488b40e8 4801c7 488b07 ff6008"))):
        elf = image is virtual_elf
        lo = 0x1000 if elf else 0x200
        project = "" if image is forwarded_image else "1000 i32 draw(Shape* x)\n"

        def probe(code, expected):
            data = image()
            data[lo:lo+len(code)] = code
            data[lo+0x70] = 0xc3
            if image is forwarded_image:
                struct.pack_into("<I", data, 0x854, 0x1000 + len(code))
            check(data, expected, (image.__name__, code.hex()), project)

        # A direct call preserves RBX on both ABIs. RSI survives on
        # Win64 only. Incoming RDX cannot transport a receiver across it.
        for save_reg, move, reload, expected in ((3, "fb" if elf else "cb", "df" if elf else "d9", True),
                                      (6, "fe" if elf else "ce", "f7" if elf else "f1", not elf),
                                      (2, "fa" if elf else "ca", "d7" if elf else "d1", False)):
            setup = bytes([0x50+save_reg])+B("4883ec20 4889"+move)
            restored = B("4889"+reload+" 4883c420")+bytes([0x58+save_reg])
            probe(setup+direct(0xe8, 0x1000+len(setup), 0x1070)+restored+tail, expected)
        save = B("48897c2420" if elf else "48894c2420")
        load = B("488b7c2420" if elf else "488b4c2420")
        for mid in (b"", B("88542422"), B("885300"), B("4883ec08")):
            probe(save+mid+load+tail, not mid)
        if image is forwarded_image:
            for other in (field[:4], B("488b4910")):
                probe(fork(field[:4], other)+field[4:], other == field[:4])
            probe(B("4889cb 85f6 75fc 4889d9")+tail, True)
            probe(B("4889cb 85f6 7405 4889d3 ebf7 4889d9")+tail, False)
        else:
            for count in (59, 60):
                probe(b"\x90"*count+tail, count == 59)

    # Move the helper after the two callers and enlarge .text. The
    # final jump owns its operand, leaving exactly 384 incoming edges.
    for count in (382, 383):
        body = b"\x90"*count+field
        data = forwarded_image()
        data[0x400:0x400] = bytes(0x200)
        header = 0x98+240
        struct.pack_into("<I", data, header+8, 0x400)
        struct.pack_into("<I", data, header+16, 0x400)
        struct.pack_into("<I", data, header+40+20, 0x600)
        data[0x400:0x400+len(body)] = body
        data[0x30e:0x313] = direct(0xe8, 0x110e, 0x1200)
        data[0xa50:0xa68] = data[0xa5c:0xa74]
        struct.pack_into("<3I", data, 0xa68, 0x1200, 0x1200+len(body), 0)
        check(data, count == 382, count, entry=0x1200)


def packed_installs(exe, path):
    from test_native_dispatch_targets import BASE, object_image, relocations
    data = object_image(B("488b4908 488b01 ff6008"))
    struct.pack_into("<I", data, 0x98+240+8, 0x200)
    struct.pack_into("<3Q", data, 0x640, 0, BASE+0x2290, BASE+0x1090)
    struct.pack_into("<2Q", data, 0x690, BASE+0x2160, BASE+0x22c0)
    struct.pack_into("16s", data, 0x6c0, b"4Node")
    relocations(data, 0x68, 0x70, 0x78, 0xa0, 0xa8, 0x248, 0x250)
    # A second vptr at +32 identifies the embedded member in the owner.
    ctor = B("488d05")+struct.pack("<i", 0x2070-0x1107)+B("488901 48894120 c3")
    data[0x300:0x300+len(ctor)] = ctor
    struct.pack_into("<II", data, 0x98+136, 0x2300, 36)
    struct.pack_into("<9I", data, 0x700, 0x1000, 0x1050, 0, 0x1100, 0x1100+len(ctor), 0, 0x1160, 0x1161, 0)
    struct.pack_into("<II", data, 0x98+112, 0x2330, 0xd0)
    struct.pack_into("<5I", data, 0x744, 3, 3, 0x2360, 0x2370, 0x2380)
    struct.pack_into("<3I", data, 0x760, 0x1160, 0x1100, 0x1000)
    struct.pack_into("<3I", data, 0x770, 0x2390, 0x23b0, 0x23d0)
    struct.pack_into("<3H", data, 0x780, 0, 1, 2)
    struct.pack_into("32s32s32s", data, 0x790, b"_ZN6Widget4makeEv", b"_ZN6WidgetC2Ev", b"_ZNK4Node4showEv")

    setup = B("488d05")+struct.pack("<i", 0x2250-0x1167)+B("66480f6ec0 488d4120 66480f6ec8")

    def linked(change="", packed="660f6cc1 0f1102"):
        body = setup+B(packed+change+" c3")
        data[0x360:0x360+len(body)] = body
        struct.pack_into("<I", data, 0x71c, 0x1160+len(body))
        path.write_bytes(data)
        cmds = ["explain 1000 96", "function-asm 1000 96", "xref 1080"]
        rows = list(map(text, run(exe, path, cmds+cmds[::-1], mode="--session-compact")))
        assert rows == rows[::-1] and "indirect-" not in rows[2], rows
        assert ("=> +0x1080" in rows[0]) == ("=> +0x1080" in rows[1]), rows
        return "if " in rows[0] and "=> +0x1080" in rows[0]

    assert linked()
    assert linked("c642ff00") and linked("488d42ff c60000")
    assert linked("c6421000")
    assert not linked(packed="660f6cc8 0f110a")
    for store in ("66c742ff0000", "c6420700", "c6420800", "c6420f00", "42c644020800",
                  "4e8d1c02 41c6430800", "4a8d1402 c6420800"):
        assert not linked(store), store


def callback_flow(exe, path):
    # A writable callback and one exported setter. The x64 runtime
    # table fixes the setter extent unless it is explicitly omitted.
    def evidence(prefix, *, lane="488915", tail="c3", inferred=False, offset=0):
        code = B(prefix+lane)
        image, entries = program([B("ff25 00000000"), code+bytes(4)+B(tail), B("31c0 c3")])
        section = 0x98+240+40
        rva, _, raw = struct.unpack_from("<III", image, section+12)
        image.extend(bytes(raw+512-len(image)))
        struct.pack_into("<III", image, section+8, 512, rva, 512)
        struct.pack_into("<I", image, section+36, 0xc0000040)
        struct.pack_into("<II", image, 0x98+112, rva+0x140, 0x90)
        struct.pack_into("<5I", image, raw+0x154, 2, 2, rva+0x170, rva+0x180, rva+0x190)
        struct.pack_into("<2I", image, raw+0x170, rva+0x100, entries[1])
        struct.pack_into("<2I", image, raw+0x180, rva+0x1a0, rva+0x1b0)
        struct.pack_into("<2H", image, raw+0x190, 0, 1)
        struct.pack_into("16s16s", image, raw+0x1a0, b"Current", b"Install")
        struct.pack_into("<i", image, 0x202, rva+0x100-entries[0]-6)
        struct.pack_into("<i", image, 0x210+len(code), rva+0x100+offset-entries[1]-len(code)-4)
        if inferred:
            struct.pack_into("<I", image, 0x98+140, 12)
        path.write_bytes(image)
        commands = ["function-asm entry", "explain entry", "xref 1000"]
        rows = list(map(text, run(exe, path, commands+commands[::-1], mode="--session-compact")))
        assert rows == rows[::-1], rows
        return rows[0]

    setter = "setter +0x1010(rdx)"
    assert evidence("").endswith(setter)
    for prefix in ("83f907 7507", "83f907 7401 c3"):
        assert evidence(prefix).endswith(setter+" if ecx=0x7")
        assert "setter" not in evidence(prefix, inferred=True)
    for prefix in ("85d2 7507", "83f907 7509 b201", "85c9 7504 31d2 eb00"):
        assert "setter" not in evidence(prefix)

    # The late arm reaches an already visited store. An incompatible
    # value removes the target, including when only AL changed.
    initial = "488d05 e9ffffff"
    def retains(change="", tail="c3", inferred=False):
        row = evidence(initial+change, lane="488905", tail=tail, inferred=inferred)
        return "retained => +0x1000" in row

    assert retains("85d2 7408", "c3 9090 ebf4")
    for alter in ("31c0", "b000"):
        assert not retains("85d2 7408", "c3 "+alter+" ebf4")
    assert not retains("85c9 7401 6690")  # competing instruction boundaries
    assert not retains(tail="e800000000 c3")
    assert not retains(tail="ffe0")
    assert retains(tail="e9 ddffffff")
    assert retains(tail="90"*4093+"c3")
    assert not retains(tail="90"*4094+"c3")

    # A qword can cross lanes only through a full, unmasked copy.
    high = "66480f6ec0 660f6cc0 "
    low = "660f6dc0 66480f7ec0"
    assert retains(high+low)
    assert retains(high+"c5f877 "+low)
    for change in ("660fefc0", "f30f7ec1", "c5fc77", "ffd3"):
        assert not retains(high+change+low)
    assert retains("66480f6ef0 ffd3 66480f7ef0")

    # Only the upper qword is the exported variable. Unpacking
    # the zeroed high lanes leaves this destination empty.
    pair = initial+"66480f6ec8 660fefc0 "
    def packed(order):
        row = evidence(pair+order, lane="0f1105", offset=-8)
        return "retained => +0x1000" in row

    assert packed("660f6cc1")
    assert not packed("660f6dc1")

def win64(exe, path):
    packed_installs(exe, path)
    callback_flow(exe, path)
    receiver_origins(exe, path)
    recursive_reset(exe, path)
    recursive_entry(exe, path)
    peer_windows(exe, path)
    peer_setup_limits(exe, path)
    sibling_limits(exe, path)
    residual_flags(exe, path)
    body_cache_orders(exe, path)
    helper_limits(exe, path)
    deferred_consumers(exe, path)
    formatted_homes(exe, path)
    bounded_object(exe, path)
    image_receivers(exe, path)
    receiver_relays(exe, path)
    helper_frontier(exe, path)
    declared_home_test(exe, path)
    copied_call(exe, path)
    sibling_stack_origins(exe, path)
    sibling_vetoes(exe, path)
    checked_scalar_stack(exe, path)
    unframed_classifier(exe, path)
    saved_above_arguments(exe, path)
    guarded_arrivals(exe, path)
    bounded_decode(exe, path)
    balanced_kills(exe, path)
    checked_amount(exe, path)
    killed_inputs(exe, path)
    receiver_exit(exe, path)
    deferred_inputs(exe, path)
    duplicate_double(exe, path)
    compared_relay(exe, path)
    vector_scratch(exe, path)
    dispatch_order(exe, path)
    outgoing_cycles(exe, path)
    joined_origins(exe, path)
    carried_index(exe, path)
    index_predicate(exe, path)
    frame_return(exe, path)
    padded_self(exe, path)
    consumed_cycles(exe, path)
    disputed_lanes(exe, path)
    result_aliases(exe, path)
    distant_owners(exe, path)
    for depth in (3, 11):
        shared_calls(exe, path, depth, "0f57c0 31c0 c3")
        for body in ("31c0 c3",                 # XMM0 pass-through
                     "0f57c0 4489c0 c3",        # R8D consumed
                     "0f57c0 660f7ed8 c3",      # XMM3 consumed
                     "4883ec28 ff13 4883c428 c3"):
            shared_calls(exe, path, depth, body)
        shared_calls(exe, path, depth, "", back_edge=True)


def sysv_cycles(exe, path):
    # RSP and the supplied width must agree on every trip. The exact
    # value can differ. A partial write or a moving frame breaks it.
    for body, complete in (("48893424", True), ("89342490", False), ("4883ec08", False)):
        setup = "4883ec08 48893c24 85ff 7406 " + body + " ebf6"
        row = probe(exe, path, setup, ARG7)
        assert (STACK in row) == complete, row
    # ESI was prepared for later. A trip that need not consume it
    # blocks the proof even if the only returning path reads RSI.
    for cycle, complete in (("4801f0", True), ("31f6 90", False), ("90 90 90", False)):
        end = "85db 7405 " + cycle + " ebf7 4801f0 4883c408 c3"
        row = probe(exe, path, "4883ec08 be34120000", "4889f8 c3", end=end)
        assert ("sub_1080(rdi)" in row) == complete, row


def sysv(exe, path):
    sysv_cycles(exe, path)
    # A tail cycle inside an ordinary call. Only one member has a
    # returning arm and only that arm reads the last register.
    for order in ((0x10c0, 0x1100, 0x1140), (0x1140, 0x10c0, 0x1100)):
        a, b, c = order
        prefix = B("4883ec08")
        wrap = prefix + direct(0xe8, 0x1080+len(prefix), a) + B("4883c408 c3")
        helpers = {a: direct(0xe9, a, b), b: direct(0xe9, b, c)}
        gate = B("4885ff 7408 48ffcf")
        branch = gate + direct(0xe9, c + len(gate), a)
        for result, expected in (("4889f0 c3", "sub_1080(rdi,rsi)"),
                                 ("4889f0 4801d0 c3", "sub_1080(rdi,rsi,rdx)")):
            row = probe(exe, path, prefix.hex(), wrap.hex(), helpers | {c: branch + B(result)})
            assert expected in row, row
        for terminal in (direct(0xe9, c, a), branch + B("ffe0"), branch + B("488b442408 c3")):
            row = probe(exe, path, prefix.hex(), wrap.hex(), helpers | {c: terminal})
            assert "sub_1080(" not in row, row


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        win64(sys.argv[1], Path(tmp) / "banks.dll")
        sysv(sys.argv[1], Path(tmp) / "banks.so")
