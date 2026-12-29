"""Physical ABI proofs on generated PE64 and ELF64 code. No fixture is executed."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_call_inputs import add_crt_import, append_unwind, direct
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


def dispatch_order(exe, path):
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


def win64(exe, path):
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
