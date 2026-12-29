"""Machine-code caller evidence. Synthetic binaries are inspected only."""

import struct
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import add_crt_import, append_unwind, direct, pe_call
from test_native_callsite import run, text
from test_native_elf import image as elf
from test_native_elf_exits import invoice
from test_native_query import program
from test_native_stack_calls import B, FIFTH, FRAME, LEAF, REGS, SIXTH, VIA, fork, view


def exchanges(exe, path):
    # A store through a private alias exercises the caller CFG projection.
    # The temporary in R10 need not have a complete, fresh definition.
    for tail, expected in (
            ("41 ba 05000000 41 87 d2", "(rbx,5,3,2,"),
            ("41 87 d2 41 87 d2", "(rbx,4,3,2,"),
            ("48 b8 0200000001000000 87 c0 49 89 03", "mem64[rsp+32]=2"),
            ("41 87 d2", None),                    # uninitialized
            ("41 b2 01 41 87 d2", None),           # partial byte
            ("66 41 ba 3344 41 87 d2", None),      # partial word
            ("44 0f 45 d1 41 87 d2", None),        # conditional
            ("48 87 4c 24 20", None),              # RSP-relative exchange
            ("4d 87 13", None)):                   # exchange through the alias
        row, = view(exe, path, LEAF, [VIA+REGS+B(tail)])
        if expected:
            assert "sub_1000(" in row and expected in row, (tail, row)
        else:
            assert "sub_1000(" not in row and "mem32[rsp+32]=7" not in row, (tail, row)


def preservation(exe, path):
    # The two target RVAs collide in the direct-mapped cache. Every
    # second leaf may change CL along one path. Repeat past 32 sites.
    for other, clobbers in (("31 c0 c3", False), ("85 d2 74 02 b1 01 c3", True)):
        before, unwind, end = FRAME
        entry = 0x10b0
        prefix = bytearray(before)
        sites = []
        for i in range(40):
            prefix += REGS[:3]                    # RCX before the helper
            prefix += direct(0xe8, entry+len(prefix), 0x10a0 if i % 2 else 0x1010)
            prefix += VIA+REGS[3:]
            sites.append(entry+len(prefix))
            prefix += direct(0xe8, sites[-1], 0x1000)
        data, entries = program([LEAF, B("31 c0 c3").ljust(0x90, b"\xcc"), B(other), prefix+end])
        assert entries == [0x1000, 0x1010, 0x10a0, entry]
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, ["01000000"]*3+[unwind])
        path.write_bytes(data)
        focus = [f"explain call:rva:{site:x} 1" for site in sites]
        full, *checks = run(exe, path, ["explain entry 4096", *focus[::-1], *focus], mode="--session-compact")
        assert text(full).count("sub_1000(") == (20 if clobbers else 40), text(full)
        for i, answer in enumerate(checks[40:]):
            assert text(answer) == text(checks[39-i]), (i, answer, checks[39-i])
            assert ("sub_1000(" in text(answer)) == (not clobbers or i % 2 == 0), (i, answer)


def chain_view(exe, path, parts, setups, *, provider=None):
    before, unwind, end = FRAME
    bodies = [body for body, _ in parts]
    sites = []
    for setup in setups:
        start = 0x1000 + sum((len(body)+15)//16*16 for body in bodies)
        sites.append(start+len(before)+len(setup))
        bodies.append(before+setup+direct(0xe8, sites[-1], 0x1000)+end)
    data, entries = program(bodies)
    callers = entries[len(parts):]
    struct.pack_into("<I", data, 0x98+16, callers[0])
    append_unwind(data, [info for _, info in parts]+[unwind]*len(setups))
    if provider:
        add_crt_import(data, provider, "abort")
    path.write_bytes(data)
    whole = [f"explain {addr:x} 128" for addr in callers]
    exact = [f"explain call:rva:{pc:x} 1" for pc in sites]
    rows = [text(r) for r in run(exe, path, exact+whole+exact[::-1], mode="--session-compact")]
    n = len(setups)
    assert rows[:n] == rows[2*n:][::-1], rows
    for single, full in zip(rows[:n], rows[n:2*n]):
        assert ("sub_1000(" in single) == ("sub_1000(" in full), (single, full)
    return rows[:n]


def forwarded_bank(exe, path):
    # RDX reaches a real use only through a helper that moves it to R8.
    # The wrapper reads RCX and R9. Its helper inspects incoming stack
    # arguments before the register bank, and R8 before the permutation.
    a = B("56 53 4883ec48 4889ce 4c89cb 488d44243c 4889442428 c744243001000000 "
          "48c744242000000000 4531c9")
    a += direct(0xe8, 0x1000+len(a), 0x1040)+B("0306 8903 4883c448 5b 5e c3")
    b = B("4883ec38 4989d2 4c8b5c2460 488b442468 03442470 4c89c1 4885c9 4d89d0 31d2")
    b += direct(0xe8, 0x1040+len(b), 0x1070)+B("4883c438 c3")
    assert 48 < len(a) <= 64 and 32 < len(b) <= 48
    info = "01040100 04620000"
    head = [(a, "01060300 0682 0230 0160 0000"), (b, info)]
    guarded = REGS[:8]+fork(B("90"))+REGS[8:]
    setups = [guarded, REGS, REGS]

    def check(middle, expected, callers=setups):
        leaf = B("4883ec38 "+middle+" 4883c438 c3")
        rows = chain_view(exe, path, head+[(leaf, info)], callers)
        assert all(("sub_1000(" in row) == expected for row in rows), (middle, rows)
        if expected:
            assert all("4" in row and "3" in row and "2" in row for row in rows), rows

    for patch in ("", "31c0 4889442430", "c644243101", "488d442430 48890424", "ff5310"):
        check("4c89442430 "+patch+" 488b442430 4831d0", not patch)

    # A transport alone is weaker. An exact home reload in a complete
    # bank at a second helper still needs independent corroboration.
    prefix = "4c89442450 4889542448 "
    bank = "41b903000000 4c8b442450 488b542448 4889d9 ff5310"
    check(prefix+bank, True)
    check(prefix+bank, True, [REGS, REGS, B("488d4c2438 ff13 830001")+REGS])
    check(prefix+bank, False, [guarded])
    check(prefix+"c644245100 "+bank, False)
    check(prefix+bank.replace("4c8b442450", "4c8b442448"), False)
    check(prefix+bank.replace("41b903000000", ""), False)


def forwarded_scratch(exe, path):
    # A mixed bank. The float survives a private spill. The scratch
    # RDX in the caller is consumed by an effective address. RCX only
    # reaches a real load in a helper after a separate leaf returns.
    info = "01040100 04420000"
    wrapper = B("4883ec28 31c0 410f2f08 720a 413b01 7405")
    wrapper += direct(0xe8, 0x1000+len(wrapper), 0x1020)+B("4883c428 c3")
    prep = B("4889d9 f30f100f 4989f0 4989d9 f30f114c2430 89f2 4c8d0c13")

    def check(expected, leaf="90 c3", stage="4889c8", load="8b00"):
        helper = B("4883ec28 "+stage+" 4c89c9 4c89c2 0f57c0 0f57d2 0f57db")
        helper += direct(0xe8, 0x1020+len(helper), 0x1050)+B(load+" 4883c428 c3")
        assert 32 < len(helper) <= 48
        parts = [(wrapper, info), (helper, info), (B(leaf), "01000000")]
        row, = chain_view(exe, path, parts, [prep])
        assert ("sub_1000(" in row) == expected, (leaf, stage, load, row)
        if expected:
            assert "sub_1000(rbx,xmm1.f32,rsi,rbx+rdx)" in row, row

    check(True)
    check(True, stage="4989ca", load="418b02")
    check(True, stage="4989cb", load="418b03")
    check(True, leaf="85c9 7402 31d2 c3")
    for leaf in ("b003 c3", "b403 c3", "85c9 7402 b003 c3", "48ffc0 c3", "ffd3 c3"):
        check(False, leaf=leaf)
    check(False, stage="89c8")
    for load in ("b001 8b00", "480f44c3 8b00", "488d18", "90", "678b00", "8b0430"):
        check(False, load=load)


def incoming_prefix(exe, path):
    # An import followed by alignment leaves one exit open. Another
    # arm consumes each incoming byte and has its own scalar result.
    # Callers can forward the first two or three positions unchanged.
    # The fifth position is observed and submitted independently.
    first = FIFTH+REGS[8:]
    second = FIFTH+REGS[14:]
    relay = "4989ca 4889f2 4c89d1"
    store = "48894a08 31c0 c3"

    def check(setups=(first, second), read="488b01 c3", spill="4c8d542450 4c89542428",
              adjacent="48c744243000000000", later="488d4c2428", between="", move=""):
        target = B("4883ec28 8b01 03c2 4401c0 4401c8 03442450 85c0 7405 4883c428 c3 "
                   "31c9 31d2 4531c0 ff15")
        target += struct.pack("<i", 0x2160-0x1000-len(target)-4)+B("90")
        target += B("90")*((-len(target)) % 16)
        info = ["01040100 04420000"]
        parts = [target]
        if move:
            transfer = B("4883ec28 "+move)
            start = 0x1000+len(target)
            to = start+((len(transfer)+10+15) & ~15)
            parts.append(transfer+direct(0xe8, start+len(transfer), to)+B("4883c428 c3"))
            info.append(info[0])
        parts += [B(read), B("31c0 c3")]
        info += ["01000000", "01000000"]
        base = len(parts)
        before, unwind, end = FRAME
        sites = []

        def next_pc():
            return 0x1000+sum((len(p)+15)//16*16 for p in parts)

        for setup in setups:
            head = before+setup
            sites.append(next_pc()+len(head))
            parts.append(head+direct(0xe8, sites[-1], 0x1000)+end)
            info.append(unwind)
        if spill is not None:
            # One more owner builds an aggregate above the group
            # before a guard. A later helper consumes its address.
            # Neither this owner nor the extra slot can supply a vote.
            head = B("4883ec68 "+spill+" "+adjacent+" 85ff")
            pc = next_pc()+len(head)+2
            code = B("660fefc0")+REGS+FIFTH+B("0f29442440")
            code += direct(0xe8, pc+len(code), 0x1000)+B(between+" "+later)
            code += direct(0xe8, pc+len(code), 0x1000+len(target))
            parts.append(head+bytes([0x74, len(code)])+code+B("4883c468 c3"))
            info.append("01040100 04c20000")
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[base-1])
        append_unwind(data, info)
        add_crt_import(data, "msvcrt.dll", "_assert")
        path.write_bytes(data)
        points = [f"explain call:rva:{pc:x} 1" for pc in sites]
        whole = [f"explain {addr:x} 128" for addr in entries[base:base+len(sites)]]
        rows = [text(r) for r in run(exe, path, points+whole+points[::-1], mode="--session-compact")]
        n = len(points)
        assert rows[:n] == rows[2*n:][::-1], rows
        for short, full in zip(rows[:n], rows[n:2*n]):
            assert ("sub_1000(" in short) == ("sub_1000(" in full), (short, full)
        return rows[:n]

    for args in ({}, dict(spill=None), dict(move=relay, read=store)):
        a, b = check(**args)
        assert "sub_1000(entry.rcx,entry.edx,3,2,mem32[rsp+32]=7)" in a, a
        assert "sub_1000(entry.rcx,entry.edx,entry.r8d,2,mem32[rsp+32]=7)" in b, b
    for args in (dict(spill=None, setups=(first,)), dict(setups=(first,)),
                 dict(spill=None, setups=(first, fork(B("89da"))+second)),
                 dict(spill=None, setups=(first, second, FIFTH+SIXTH+REGS)),
                 dict(spill="4889442428"), dict(read="31c0 c3"), dict(read="4889c8 c3"),
                 dict(move=relay, read="4889c8 c3"), dict(move=relay, read="894a08 31c0 c3"),
                 dict(move="4989ca 4889f2 4489d1", read=store),
                 dict(move=relay+" 85ff 7403 4889c1", read=store),
                 dict(adjacent=""), dict(between="4883ec10 4883c410"),
                 dict(between="4889442428"), dict(later="488d4c2430")):
        rows = check(**args)
        assert all("sub_1000(" not in row for row in rows), (args, rows)


def terminal_bank(exe, path):
    # The first helper consumes the forwarded R8 / R9 after a long
    # prefix. Only the authenticated second helper proves a terminal
    # continuation. The final NOP is deliberately present in both.
    a = B("4883ec38 0111 c744242007000000")
    a += direct(0xe8, 0x1000+len(a), 0x1020)
    a += direct(0xe8, 0x1000+len(a), 0x10d0)+B("90")
    c = B("4883ec28 ff15")+struct.pack("<i", 0x2160-0x10d0-10)+B("90")
    guarded = REGS[:8]+fork(B("90"))+REGS[8:]
    for provider, consume, expected in (("msvcrt.dll", "4401c0 4401c8", True),
                                        ("msvcrt.dll", "4401c0 909090", False),
                                        ("local.dll", "4401c0 4401c8", False)):
        b = B("8b442428")+B("90")*154+B(consume+" c3")
        parts = [(a, "01040100 04620000"), (b, "01000000"), (c, "01040100 04420000")]
        rows = chain_view(exe, path, parts, [guarded, REGS], provider=provider)
        for row in rows:
            assert ("sub_1000(" in row) == expected, row
            assert ("noreturn" in row) == (provider == "msvcrt.dll"), row


def terminal_sources(exe, path):
    # The entry reads two GPRs. It forwards R8 and R9 to a helper
    # which saves both, calls through memory and consumes both on its
    # ordinary return. The next helper terminates via a verified IAT.
    a = B("56 53 4883ec38 4889cb 89d6 015104 c70100000000 "
          "48c744242800000000 48c744242000000000 4889da")
    a += direct(0xe8, 0x1000+len(a), 0x1040)+B("4531c9 4531c0 89f2 4889d9")
    a += direct(0xe8, 0x1000+len(a), 0x1070)+B("90")
    b = B("56 57 4883ec38 4c89c6 4c89cf 4889f1 4889fa ff13 4885f6 4885ff 4883c438 5f 5e c3")
    c = B("4883ec28 ff15")+struct.pack("<i", 0x2160-0x1070-10)+B("90")
    info = "01040100 04420000"
    parts = [(a, "01060300 0662 0230 0160 0000"), (b, "01060300 0662 0270 0160 0000"), (c, info)]
    assert len(a) == 63 and len(b) == 33

    def check(prep, expected, extra=(), copies=2):
        row = chain_view(exe, path, parts+list(extra), [REGS]*copies+[prep+REGS], provider="msvcrt.dll")[-1]
        assert ("sub_1000(" in row) == expected and "noreturn" in row, (prep.hex(), extra, row)
        if expected:
            assert "edx=4" in row and "r8d=3" in row and "r9d=2" in row, row

    exposed = B("488d4c2438 ff13")
    opaque = B("488d442438 4889442440 488b4318")
    mark = B("488d442420")
    bump = B("830001")
    check(exposed+bump, True)
    check(exposed+bump, False, copies=0)
    check(opaque+B("894008"), True)
    check(opaque+B("4889c5 83450401"), True)
    # An independent bank cannot disprove a real conflicting store.
    # Keep it even if only one predecessor formed the frame address,
    # or if a move, exchange or a spill hides that predecessor.
    for code in (mark+bump, fork(mark)+bump, fork(mark)+B("8900"),
                 fork(mark)+B("4889c5 83450001"), fork(mark)+B("4987c2 41830201"),
                 fork(mark)+B("66480f6ee8 66480f7ee8")+bump,
                 fork(mark)+B("4889442440 ff13 488b442440")+bump,
                 B("8344040001"), B("0f57c0")+bump, bump+FIFTH,
                 bump+fork(B("c644242001"))):
        check(exposed+code, False)

    # A nested direct prefix can replace a stale RAX independently.
    # No such conclusion follows from volatility, a low-byte write,
    # a read before the write or a copy of the competing address.
    wrapper = B("4883ec28")+direct(0xe8, 0x1084, 0x1090)+B("4883c428 c3")
    setup = B("488d4c2420")+mark
    setup += direct(0xe8, 0x1104+len(setup), 0x1080)+bump
    for leaf in ("4889d0 c3", "4889c8 c3", "488d442458 c3", "b001 c3", "488d4004 c3",
                 "89c2 4889d0 c3", "85db 7403 4889d0 c3", "4889d0 4889c8 c3", "90 c3"):
        check(setup, leaf == "4889d0 c3", [(wrapper, info), (B(leaf), "01000000")])

    # The first write is independent, but a later path can return the
    # outgoing address in RCX. A byte store through that result still
    # conflicts with claiming a closed register-only input bank.
    for stale in (b"", mark):
        args = B("488d4c2420 488d5310")+stale
        call = args+direct(0xe8, 0x1104+len(args), 0x1080)
        for body in ("4885c9 7403 4889c8", "4885d2 7503 4889c8",
                     "4885c9 480f45c1", "66480f6ec1 66480f7ec0",
                     "48894c2408 488b442408"):
            leaf = B("4889d0 "+body+" c3")
            assert len(leaf) <= 16
            extra = [(wrapper, info), (leaf, "01000000")]
            check(call+B("c60007"), False, extra)
            check(call+B("488b4318 c60007"), True, extra)
        safe = B("4889d0 4885c9 7403 4889d0 c3")
        check(call+B("c60007"), True, [(wrapper, info), (safe, "01000000")])

    # The wrapper can itself replace the nested result before returning.
    longer = B("4883ec28")+direct(0xe8, 0x1084, 0x10a0)+B("4889c8 4883c428 c3")
    assert len(longer) == 17
    args = B("488d4c2420 488d5310")+mark
    call = args+direct(0xe8, 0x1114+len(args), 0x1080)
    check(call+B("c60007"), False, [(longer, info), (B("4889d0 c3"), "01000000")])


def recursive_bank(exe, path):
    # The third ordinal is copied early. The body also has an ordinary
    # return independent of the recursive path and a tail that exposes
    # its own home area. A short prefix is insufficient here.
    reset = B("4883c438")
    entry = B("4883ec38 4889d0 4589c1 4801c8 7405")+reset+B("c3")
    entry += B("90")*512+B("48894c2428 4489442430 4585c9")
    setups = [REGS[:8]+fork(B("90"))+REGS[8:14], REGS[:14], REGS[8:14]]
    full = B("4889c2 448b442430 488b4c2428")
    info = "01040100 04620000"
    for setup in (full, B("4889c2 488b4c2428"), full+B("4589c1"),
                  full+B("89442420"), full+B("0f57c0")):
        start = 0x1000+len(entry)+2
        body = (start+5+len(setup)+5+len(reset)+5+15) & ~15
        recursive = direct(0xe8, start, body)+setup+direct(0xe8, start+5+len(setup), 0x1000)
        a = entry+bytes([0x74, len(recursive)])+recursive+reset
        a += direct(0xe9, 0x1000+len(a), body+16)
        h = B("4883ec38 4c89442450 4c894c2458 4c8d4c2450 4c894c2428")
        h += direct(0xe8, body+16+len(h), body)+reset+B("c3")
        rows = chain_view(exe, path, [(a, info), (B("31c0 c3"), "01000000"), (h, info)], setups)
        assert all(("sub_1000(" in row) == (setup == full) for row in rows), (setup.hex(), rows)
        if setup == full:
            assert "entry.rcx,entry.rdx,3" in rows[-1], rows


def recursive_numeric(exe, path):
    # The accumulator lives either in a nonvolatile vector or in a
    # private slot. Both direct self edges and independent callers must
    # agree on the same integer locations. Never infer the recursive
    # site's operands from an unverified self call alone.
    def check(target, pc, unwind, prep=b"", after="f20f59c6", frame=FRAME):
        outer, = view(exe, path, target, [prep], after=B(after), target_unwind=unwind, frame=frame)
        exact = f"explain call:rva:{pc:x} 1"
        replies = run(exe, path, [exact, "explain 1000 128", exact], mode="--session-compact")
        row, full, again = map(text, replies)
        assert row == again and ("sub_1000(" in row) == ("sub_1000(" in full), replies
        if "sub_1000(" in row:
            assert "sub_1000(rcx,edx)" in row, row
        if "sub_1000(" in outer:
            assert "sub_1000(entry.rcx,entry.edx)" in outer, outer
        return "sub_1000(" in outer, "sub_1000(" in row

    def preserved(assign="4889f1 89fa", combine="f20f58f0", after="f20f59f0", setup="", body=""):
        head = B("56 57 53 4883ec30 0f29742420 4889ce 89d3 0f57f6 833901 85d2")
        setters = B(assign)
        pc = 0x1000+len(head)+4+len(setters)
        loop = setters+direct(0xe8, pc, 0x1000)+B(combine+" ffc7 39df "+body)
        loop += b"\x75"+bytes([256-len(loop)-2])
        target = head+b"\x7e"+bytes([len(loop)+2])+B("31ff")+loop+B("0f28c6 0f28742420 4883c430 5b 5f 5e c3")
        prep = B("4c8b4120 4c8b4928 4d29c8 f2490f2af0 "+setup)
        info = "010c0600 0c68 0200 0752 0330 0270 0160"
        frame = B("4883ec48 0f29742430"), "01090300 09680300 04820000", B("0f28742430 4883c448 c3")
        return check(target, pc, info, prep, after, frame)

    assert preserved() == (True, True)
    assert preserved(combine="f30f58f0", after="f30f59f0") == (True, True)
    for case in (dict(combine="f30f58f0"), dict(setup="4531c9"), dict(after="90 f20f59f0")):
        assert preserved(**case) == (False, True), case
    for case in (dict(assign="4889f1 89fa 4531c0"), dict(assign="4889f1 6689fa"),
                 dict(assign="4889f1 89fa c744242001000000"), dict(combine="0f57c0 f20f58f0"),
                 dict(body="41ffd7")):
        assert preserved(**case) == (False, False), case

    def spilled(save="48894c2440", load="488b4c2440", restore="f20f104c2428", before=""):
        head = B("4883ec38 448b01 85d2 660fefc9")
        setters = B("89c2 4489442424 89442420 "+save+" f20f114c2428")
        pc = 0x1000+len(head)+4+len(setters)
        loop = setters+direct(0xe8, pc, 0x1000)+B("8b442420 448b442424 "+load+" "+restore)
        loop += B("83c001 4139c0 "+before+" f20f58c8")
        loop += b"\x75"+bytes([256-len(loop)-2])
        target = head+b"\x7e"+bytes([len(loop)+2])+B("31c0")+loop+B("660f28c1 4883c438 c3")
        return check(target, pc, "01040100 04620000", B("85db"), "f20f59c8")[1]

    assert spilled()
    for case in (dict(save="48894c2430", load="488b4c2430"), dict(save="4889542448", load="488b542448"),
                 dict(save="48894c2440 8944242c"), dict(load="488b4c2448"),
                 dict(restore="f30f104c2428"), dict(before="0f57c0")):
        assert not spilled(**case), case


def scalar_continuations(exe, path):
    # Two live scalar temporaries and an integer loop counter share
    # the positional argument bank. Only the three integer inputs
    # are consumed by the helper. The caller immediately uses XMM0
    # and the unchanged XMM3 together on the back edge.
    def check(prefix="", initial=B("f30f101f"), setup="", after="0f2ec3"):
        target = B(prefix+" 4401c2 8b01 01d0 0f57c0 f30f2ac0 c3")
        start = B("f30f105704")+initial+B("4531c9")
        setters = B("4589c8 89da 4889f1 "+setup)
        use = B(after)
        tail = len(setters)+len(use)+7
        index = B("4183c101 4539d1 74")+bytes([tail])
        update = B("f30f58d0 0f2fd6 77")+bytes([len(index)+tail])+index
        head = start+bytes([0xeb, len(update)])+update+setters
        trailer = use+bytes([0x75, 256-len(update)-tail])
        row, = view(exe, path, target, [head], after=trailer)
        return row

    for after in ("0f2ec3", "0f28cb f30f58d8"):
        row = check(after=after)
        assert "sub_1000(rsi,edx=ebx,r9d)" in row, row
    mixed = fork(B("f30f101f"), B("f20f101f"))
    for case in (dict(prefix="0f57db"), dict(prefix="85d2 7403 0f57db"), dict(prefix="0f28cb"),
                 dict(prefix="c5fc77"), dict(prefix="0f57d2"), dict(setup="4531c9"),
                 dict(initial=mixed), dict(initial=B("f20f101f")), dict(after="0f28c3 f30f58d8"),
                 dict(after="660f2ec3"), dict(after="0f2ec2"), dict(after="90 0f2ec3")):
        row = check(**case)
        assert "sub_1000(" not in row, (case, row)


def vector_banks(exe, path):
    # Unnamed MSVC vectorcall is ambiguous with Win64. XMM4/5 are
    # volatile temporaries only after a definition on every path.
    adds = B("f30f58c1 f30f58c2 f30f58c3 f30f58c4 f30f58c5 c3")
    caller = b"".join(B("f30f10")+bytes([8*i+3]) for i in range(6))
    for head, closed in (("", False), ("0f57e4", False), ("0f57ed", False),
                         ("85c0 7403 0f57e4 0f57ed", False), ("0f57e4 0f57ed", True)):
        row, = view(exe, path, B(head)+adds, [caller])
        assert ("sub_1000(" in row) == closed, (head, row)
        if not head:
            assert "xmm4.lo32" in row and "xmm5.lo32" in row, row

    # Legacy CVTSI2SD preserves the high half of XMM4. A MOVAPS
    # transfers it to XMM3, but a later scalar MULSD never reads it.
    # A full store, shuffle or return of the alias would expose it.
    head = B("f2480f2ae1 0f28dc f20f59db")
    tail = B("f20f2cc3 03c2 c3")
    for middle, safe in (("", True), ("0f28c3 0f57c0", True), ("0f115b10", False),
                         ("0f28c3", False), ("0f15db", False), ("0fc6db4e", False)):
        row, = view(exe, path, head+B(middle)+tail, [REGS[:8]])
        assert ("sub_1000(" in row) == safe, (middle, row)

    # A merged insert into XMM5 initializes only the selected bytes.
    # An extract from the adjacent element needs a vectorcall input.
    for put, take in (("660f3a20e9", "660f3a14e8"), ("660fc4e9", "660fc5c5"),
                      ("660f3a22e9", "660f3a16e8"), ("66480f3a22e9", "66480f3a16e8"),
                      ("c4e35122e9", "c4e37916e8")):
        for slot in ("00", "01"):
            row, = view(exe, path, B(put+"00 "+take+slot+" 03c2 c3"), [REGS[:8]])
            assert ("sub_1000(" in row) == (slot == "00"), (put, take, slot, row)
    row, = view(exe, path, B("660f3a20e900 660fc5c500 03c2 c3"), [REGS[:8]])
    assert "sub_1000(" not in row, row


def mark_names(data, names):
    struct.pack_into("<II", data, 0x8c, len(data), len(names))
    table = bytearray(4)
    for name, rva in names:
        data.extend(struct.pack("<IIIhHBB", 0, len(table), rva-0x1000, 1, 0x20, 2, 0))
        table.extend(name.encode("ascii")+b"\0")
    struct.pack_into("<I", table, 0, len(table))
    data.extend(table)


def shared_ctor(exe, path):
    setup = "4889d9 f20f100f f20f105708"
    aliases = ("_ZN4Vec2C1Edd", "_ZN4Vec2C2Edd")

    def check(stores="f20f1109 f20f115108", group=setup, names=aliases):
        target = B(stores+" c3")
        entry = 0x1000+(len(target)+15)//16*16
        before = B("4883ec38 "+group)
        pc = entry+len(before)
        caller = before+direct(0xe8, pc, 0x1000)+B("4883c438 c3")
        data, (_, start) = program([target, caller])
        assert start == entry
        append_unwind(data, ["01000000", "01040100 04620000"])
        mark_names(data, [(name, 0x1000) for name in names])
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        row, = run(exe, path, [f"explain call:rva:{pc:x} 1"])
        return text(row)

    # A VTT in RDX would shift the first double to XMM2. Require
    # matches for the observed receiver, both exact scalar uses and
    # the whole local submission. A constructor alias alone is weak.
    assert "sub_1000(rbx,xmm1.f64,xmm2.f64)" in check()
    for bad in (dict(group=setup+" 4889f2"), dict(group=setup+" f20f101e"),
                dict(group=setup.replace("4889d9", "")), dict(group=setup.replace("f20f100f", "")),
                dict(group=setup.replace("f20f100f", "f30f100f")),
                dict(stores="488911 f20f115108 f20f115910"),
                dict(stores="f20f1109"), dict(stores="f30f1109 f20f115108"),
                dict(names=(aliases[0], "_ZN4Vec3C2Edd"))):
        row = check(**bad)
        assert "sub_1000(" not in row and "Vec2(" not in row, (bad, row)


def member_transfers(exe, path):
    # The two qualified methods take the same unmodified bank. The
    # destination uses each explicit pointer before a fixed FP import.
    # Neither an unqualified same-name function nor a changed owner
    # can establish an unused implicit receiver.
    method = "_ZNK4Plot5slopeEPdS0_"
    caller = "_ZNK4Plot4testEPdS0_"

    def check(source=caller, callee=method, setup="", module="api-ms-win-crt-math-l1-1-0.dll",
              result="b801000000", prefix="f20f1002 f2410f1008", **kw):
        head = B("4883ec28 "+prefix+" ff15")
        target = head+struct.pack("<i", 0x2160-0x1010-len(head)-4)+B("4883c428 c3")
        entry = 0x1010+(len(target)+15)//16*16
        before = B("4883ec28 "+setup)
        pc = entry+len(before)
        call = before+direct(0xe8, pc, 0x1010)+B(result+" 4883c428 c3")
        data, (_, where, start) = program([B("31c0 c3"), target, call])
        assert where == 0x1010 and start == entry
        append_unwind(data, ["01000000", "01040100 04420000", "01040100 04420000"])
        add_crt_import(data, module, "atan2", **kw)
        mark_names(data, [(callee, where), (source, entry)])
        path.write_bytes(data)
        row, body, repeat = run(exe, path, [f"explain call:rva:{pc:x} 1", f"explain {entry:x} 40",
                                           f"explain call:rva:{pc:x} 1"])
        assert row == repeat
        return text(row)

    assert "Plot::slope(entry.rcx,entry.rdx,entry.r8)" in check()
    for bad in (dict(source=caller.replace("Plot", "View")), dict(source=caller.replace("NK", "N")),
                dict(source=caller.replace("Pd", "Pi")), dict(setup="b101"), dict(setup="4189d0"),
                dict(module="other.dll"), dict(writable=True), dict(delayed=True),
                dict(prefix="f20f1002 f2410f1008 488901")):
        row = check(**bad)
        assert "Plot::slope(" not in row, (bad, row)


def stack_scalar_relay(exe, path):
    # The last input takes an untyped MOVD/Q to a stack argument in
    # the next call. Its exact arithmetic consumer sets the precision.
    def check(consumer="f30f104c2430 f30f59c9 c3", assign="660f7e742428",
              overwrite="", tail=False, first="0f57c0 c3"):
        begin = B("4883ec48 0f29742430 8b01 01d0 4401c0 0f28f3 0f57c0 0f57c9 0f57d2")
        head = begin+direct(0xe8, 0x1000+len(begin), 0x1060)
        head += B("c744242000000000 "+assign+" "+overwrite)
        target = head+direct(0xe8, 0x1000+len(head), 0x1070)+B("0f28742430 4883c448 c3")
        assert len(target) <= 96 and len(B(first)) <= 16
        children = [B(first)]+([direct(0xe9, 0x1070, 0x1080)] if tail else [])+[B(consumer)]
        row, = view(exe, path, target.ljust(96, b"\xcc"), [B("4889d9 89f2 4189f8 0f28df")],
                    children=children, target_unwind="01090300 09680300 04820000")
        return row

    single = "sub_1000(rbx,esi,edi,xmm3.f32)"
    assert single in check() and single in check(tail=True)
    assert single in check(first="c5f877 c3")
    assert single in check(assign="c5f877 660f7e742428")
    assert single in check(assign="85db 7403 0f28f6 660f7e742428")
    assert "sub_1000(rbx,esi,edi,xmm3.f64)" in check("f20f104c2430 f20f59c9 c3", "660fd6742428")
    # An unrelated result buffer must not turn an untouched integer
    # alternative into an argument. A real R9D use still conflicts.
    assert single in check(first="4889c8 f30f58db f30f1118 0f57c0 c3")
    for bad in (dict(first="4889c8 f30f58db 448908 0f57c0 c3"),
                dict(first="4889c8 f30f1118 0f57c0 c3"),
                dict(first="0f57f6 c3"), dict(first="c5fc77 c3"), dict(first="41ffd3 c3"),
                dict(assign="c5fc77 660f7e742428"), dict(assign="85db 7403 0f57f6 660f7e742428"),
                dict(assign="85db 7406 660f7e742428"), dict(overwrite="85db 7405 c644242900"),
                dict(overwrite="85db 7408 c744242800000000"),
                dict(overwrite="4c8d542428 41c60200"), dict(overwrite="c644242900"),
                dict(overwrite="c744242800000000"), dict(consumer="f30f104c2430 c3"),
                dict(consumer="f30f104c2438 f30f59c9 c3"), dict(consumer="f20f104c2430 f20f59c9 c3")):
        row = check(**bad)
        assert "sub_1000(" not in row, (bad, row)


def scalar_copy(exe, path):
    # A bit-preserving store alone leaves scalar and bit pattern
    # indistinguishable. A typed fresh load can close the choice.
    prefix = B("4889f2")+fork(B("90"))
    values = [prefix+B("4889d9 "+src) for src in (
        "f20f100e", "660f28ce", "66480f6ec8", "f30f100e", "f20f100e 4889fa")]
    good, *bad = view(exe, path, B("488b01 f20f1108 c3"), values)
    assert "sub_1000(rbx,xmm1.f64)" in good, good
    for row in bad:
        assert "sub_1000(" not in row, row

    # Two separate numeric operands can each carry half of XMM1.
    # A low-half and high-half read do not add up to a double when
    # neither operand receives the original ordered pair.
    for ops, whole in (("0f28d1 0f57db f20f58d3", True),
                       ("0f28d1 0f57db f30f10d3 0f57c0 f30f10c1 f20f58d0", False)):
        body = B("488b01 "+ops+" 0f28c2 c3")
        setups = [fork(B("90"))+B("4889d9 "+move) for move in ("0f28ce", "f20f100e")]
        for row in view(exe, path, body, setups):
            assert ("sub_1000(rbx,xmm1.f64)" in row) == whole, (ops, row)
            if not whole:
                assert "sub_1000(" not in row, row


def return_alternatives(exe, path):
    # A scalar default in XMM2 reaches XMM0 only on the null arm.
    # The other arm computes a scalar with an independently known
    # precision. A live vector alone cannot furnish the missing type.
    target = "4885c9 7408 f20f1011 f20f58d1 0f28c2 c3"
    setup = "4889d9 f20f100f f20f107708 0f28d6"
    frame = (B("4883ec48 0f29742430"), "01090300 09680300 04820000",
             B("0f28742430 4883c448 c3"))

    def check(body=target, group=setup, between=b"", helper=None, after=""):
        code = B(body)
        children = []
        if helper is not None:
            code = B(body.replace("4885c9", "4885c9 780e"))+direct(0xe9, 0x1013, 0x1020)
            head = B("4883ec28 31d2 4531c0 4531c9 660fefc0 660fefdb f20f104908 "+helper)
            children = [head+direct(0xe8, 0x1020+len(head), 0x1000)+B(after+" 4883c428 c3")]
        row, = view(exe, path, code, [B(group)+between], frame=frame, children=children)
        return row

    double = "sub_1000(rbx,xmm1.f64,xmm2.f64)"
    assert double in check()
    assert "sub_1000(rcx,xmm1.f64,xmm2.f64)" in check(between=fork(B("90")))
    single = check(target.replace("f20f", "f30f"), setup.replace("f20f", "f30f"))
    assert "sub_1000(rbx,xmm1.f32,xmm2.f32)" in single, single
    # A tail helper may call the root. Its fallback must agree on
    # width and cannot serve as the independent arithmetic witness.
    assert double in check(helper="f20f1011")
    for bad in (dict(group=setup.replace("f20f1077", "f30f1077")),
                dict(group=setup.replace("f20f107708 ", "")),
                dict(group=setup.replace("0f28d6", "0f57f6 0f28d6")),
                dict(group=setup+" 4189c0"), dict(between=fork(B("f30f1016"))),
                dict(body=target.replace("f20f58d1", "660f58d1")),
                dict(helper=""), dict(helper="f30f1011"), dict(helper="0f57d2"),
                dict(helper="f20f1011", after="0f57c0")):
        row = check(**bad)
        assert "sub_1000(" not in row, (bad, row)


def restored_scalars(exe, path):
    # Nonvolatile precision must survive a proven direct transfer,
    # and disappear on a clobber or an unsupported frame.
    target = B("4885c9 7408 f20f1011 f20f58d1 0f28c2 c3")
    save = B("4883ec48 0f29742430")
    undo = B("0f28742430 4883c448 c3")
    frame = "01090300 09680300 04820000"
    setup = save+B("f20f107708")

    def check(body, unwind=frame, indirect=False, nested="", external=None):
        child = B(body)
        nested_parts = [B(nested)] if nested else []
        start = 0x1020+sum((len(p)+15)//16*16 for p in [child, *nested_parts])
        prefix = setup+(B("ffd0") if indirect else direct(0xe8, start+len(setup), 0x1020))
        prefix += B("4889d9 f20f100f 0f28d6")
        pc = start+len(prefix)
        data, entries = program([target, child, *nested_parts, prefix+direct(0xe8, pc, 0x1000)+undo])
        struct.pack_into("<I", data, 0x98+16, start)
        append_unwind(data, ["01000000", unwind]+["01000000"]*len(nested_parts)+[frame])
        if external:
            add_crt_import(data, *external)
        path.write_bytes(data)
        row, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
        return text(row)

    good = (save+B("0f57f6")+undo).hex()
    for row in (check(good), check("c3", "01000000")):
        assert "sub_1000(rbx,xmm1.f64,xmm2.f64)" in row, row
    for row in (check(good, indirect=True), check("0f57f6 c3", "01000000"),
                check(good.replace("0f28742430","0f28742420")),
                check(good.replace("0f28742430","660f6e742430")),
                check(good.replace("0f57f6","0f57f6 85c0 7405")),
                check(good.replace("0f57f6","0f57f6 890424 89442430")),
                check(good, frame.replace("096803", "096802"))):
        assert "sub_1000(" not in row, row

    # A nested call owns only its four home slots, not the saved
    # XMM6 at the parent's RSP+48. It may change XMM6 itself only
    # when the parent performs a matching full-width restore.
    for stored in (True, False):
        begin = save+B("0f57f6") if stored else B("4883ec28 909090")
        child = begin+direct(0xe8, 0x1020+len(begin), 0x1040)+(undo if stored else B("4883c428 c3"))
        info = frame if stored else "01040100 04420000"
        for code, ok in (("c3", True), ("0f57ff c3", True),
                         ("0f57f6 c3", stored), ("c5fc77 c3", stored),
                         ("4889442418 0f57f6 c3", stored), ("4889442438 c3", False),
                         ("488903 c3", False), ("ffd0 c3", False)):
            row = check(child.hex(), info, nested=code)
            assert ("sub_1000(" in row) == ok, (code, stored, row)

    # Induct only on normal returns of a direct recursive call. A
    # branch into the epilogue or an unbounded write breaks the proof.
    for branch, ok in (("85d2 7405", True), ("85d2 740a", False),
                       ("89542430 85d2 7405", False), ("890b 85d2 7405", False)):
        begin = save+B("0f57f6 "+branch)
        body = begin+direct(0xe8, 0x1020+len(begin), 0x1020)+undo
        row = check(body.hex())
        assert ("sub_1000(" in row) == ok, (branch, row)

    begin = save+B("0f57f6 ff15")
    body = begin+struct.pack("<i", 0x2160-0x1020-len(begin)-4)+undo
    for dll, name, ok in (("msvcrt.dll", "floor", True), ("msvcrt.dll", "_wassert", True),
                          ("plugin.dll", "floor", False), ("msvcrt.dll", "memcpy", False)):
        row = check(body.hex(), external=(dll, name))
        assert ("sub_1000(" in row) == ok, (dll, name, row)


def declared_scalars(exe, path):
    # R9D was live before a split. Four independent typed consumers
    # and a matching fixed declaration exclude a fourth integer.
    # The second call needs a separate all-path preservation proof.
    combine = "0f2ed1 f30f58c1 f30f58c2 f30f58c3"

    def check(kind="ffff", target=combine, third="f30f105608", last="f30f105e0c",
              before="", after="", resume=""):
        head = B("41b90a000000 "+third+" "+last)+fork(B("90"))
        low = B("f30f104e04 0f28c1 f30f5c06")
        body = B(target+" c3")
        entry = 0x1000+((len(body)+15) & ~15)
        setup = head+low+B(before)
        first = entry+len(FRAME[0])+len(setup)
        setup += direct(0xe8, first, 0x1000)+B(after)+low+B(resume)
        second = entry+len(FRAME[0])+len(setup)
        label = "_ZN3Row6insertE"+kind if kind else ""
        view(exe, path, body, [setup], linkage=label, pages=True)
        tokens = [f"explain call:rva:{pc:x} 1" for pc in (first, second)]
        results = run(exe, path, [tokens[1], f"explain {entry:x} 128", tokens[0], tokens[1]],
                      mode="--session-compact")
        back, full, first_row, second_row = map(text, results)
        assert back == second_row, results
        out = []
        for row in (first_row, second_row):
            inferred = "insert(" in row or "sub_1000(" in row
            if inferred:
                assert "insert(xmm0.f32,xmm1.f32,xmm2.f32,xmm3.f32)" in row, row
            out.append(inferred)
        assert sum(out) == full.count("insert(")+full.count("sub_1000("), results
        return tuple(out)

    assert check() == (True, True)
    for case in (dict(kind=""), dict(before="41b905000000"), dict(before="66490f7ed9"),
                 dict(last="0f285e0c"), dict(third="f20f105608")):
        assert check(**case) == (False, False), case
    for case in (dict(after="41b905000000"), dict(resume="66490f7ed9"), dict(target=combine+" 0f57db")):
        assert check(**case) == (True, False), case


def classified_scalars(exe, path):
    # Only the helper sees the FP lane. Its IEEE classification must
    # agree with a real typed setter, including the precision. A raw
    # integer copy in either direction cannot meet both requirements.
    before = B("53 4883ec20 89cb 89d9")
    wrapper = before+direct(0xe8, 0x1000+len(before), 0x1020)+B("03c3 4883c420 5b c3")
    setup = "89d9 f20f100f"
    classify = "66480f7ec8 4989c2 49c1ea34 4181e2ff070000 4181faff070000 7402"

    def check(test=classify, setter=setup, clear="660fefc0 "):
        target = B(clear+test+" ffc1 8bc1 c3")
        row, = view(exe, path, wrapper, [B(setter)], children=[target], target_unwind="01050200 05320130")
        return row

    assert "sub_1000(ebx,xmm1.f64)" in check()
    # Converting an integer consumes the old ordinal. Copying its
    # bits into the paired bank can be a variadic duplicate.
    for op, ok in (("f20f2aca", True), ("f2480f2aca", True), ("c5f32aca", True),
                   ("66480f6eca", False), ("f30f2aca", False), ("f20f2aca 66480f7eca", False)):
        setter = B("89f2")+fork(B("90"))+B("89d9 "+op)
        row = check(setter=setter.hex())
        assert ("sub_1000(ebx,xmm1.f64)" in row) == ok, (op, row)
    # A clamp can choose a field of EDX into a freshly initialized
    # temporary. A missing guard arm, partial input or identity
    # operation does not provide that field on every path.
    for extract, ok in (("c1ea0d 83e27f", True), ("c1ea0d", True), ("83e27f", True),
                        ("c1ea20 83e2ff", False), ("83e2ff", False), ("", False),
                        ("8a16 c1ea0d 83e27f", False), ("85ff 7403 c1ea0d", False)):
        setup = B(extract+" 83fa03 b803000000 0f43c2")+fork(B("90"))
        setup += B("83f83d b93d000000 0f42c8 83e91f f20f100f")
        row = check(setter=setup.hex())
        assert ("sub_1000(ecx,xmm1.f64)" in row) == ok, (extract, row)
    narrow = "660f7ec8 4189c2 41c1ea17 4181e2ff000000 4181faff000000 7502"
    assert "sub_1000(ebx,xmm1.f32)" in check(narrow, "89d9 f30f100f")
    # XMM0 can still be forwarded to a return. Keep the two positive
    # positions without claiming that they are the whole signature.
    assert "call +0x1000 [in ecx=ebx,xmm1.f64]" in check(clear="")
    for setter in ("89d9 f30f100f", "89d9 66480f6eca", "89d9 660f28ce", "89d9 f20f100f ba01000000"):
        row = check(setter=setter)
        assert "sub_1000(" not in row and "xmm1.f64" not in row, row
    for old, new in (("ea34", "ea33"), ("e2ff07", "e2ff03"), ("faff07", "faff03"),
                     ("7402", "85c0 7402"), ("4989c2", "4989c2 41b201"), ("4989c2", "4189c2")):
        row = check(classify.replace(old, new))
        assert "sub_1000(" not in row and "xmm1.f64" not in row, row


def aligned_status(exe, path):
    # An ordinary output argument and a narrow status on every RET.
    # A different arm ends with a fixed import and alignment. Neither
    # the caller nor the callee may acquire a no-return contract.
    def align(head, start):
        return head+B("ff15")+struct.pack("<i", 0x2160-start-len(head)-6)+B("90")

    def branch(head, good):
        return head+B("85c0 75")+bytes([len(good)])+good

    def check(extra="", result="31c0", setup="4889d9 4889fa f30f1016 4d89e1",
              neighbor="31c0 c3", fill=b"\x90", partial=True):
        head = B("4883ec28 f30f2cc2 0301 0302 418901")
        target = align(branch(head, B(result+" 4883c428 c3"))+
                       B("41b806000000 488d1530000000 488d0d35000000"), 0x1000)
        entry = 0x1000+(len(target)+15)//16*16
        before = B("4883ec38")
        block = B(extra+" "+setup)
        pc = entry+len(before)+4*partial+len(block)
        block += direct(0xe8, pc, 0x1000)+B("4883c438 c3")
        caller = align(branch(before, block), entry) if partial else before+block
        data, (_, outer, tail) = program([target, caller, B(neighbor)])
        assert entry == outer
        for end, after in ((0x1000+len(target), entry), (entry+len(caller), tail)):
            data[0x200+end-0x1000:0x200+after-0x1000] = fill*(after-end)
        append_unwind(data, ["01040100 04420000", "01040100 04620000", "01000000"])
        add_crt_import(data, "ucrtbase.dll", "_assert")
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        site = f"explain call:rva:{pc:x} 1"
        first, body, again = run(exe, path, [site, "explain 1000 64", site])
        assert first == again, (first, again)
        assert "noreturn" not in text(body), body
        return text(first)

    for partial in (True, False):
        row = check(partial=partial)
        assert "sub_1000(rbx,rdi,xmm2.f32,r12)" in row, row
    for bad in (dict(result="4c89c8"), dict(extra="c644242001"), dict(extra="41b804000000"),
                dict(extra="4883c408"), dict(neighbor="ebee"), dict(fill=b"\xcc"),
                dict(setup="4889d9 4889fa f20f1016 4d89e1"), dict(setup="4889d9 4889fa f30f1016")):
        row = check(**bad)
        assert "sub_1000(" not in row, (bad, row)


def scalar_spills(exe, path):
    # The mangling identifies two named types without specifying a
    # machine width for them. Both need real low-byte consumers and
    # independent caller definitions. The scalar crosses a CFG join.
    name = "_ZNK4Pill6insertE3Dir4Modef"
    prep = B("4889d9 ba03000000 41b801000000 f30f101f")
    body = B("f30f115c2420 410fb6c0 0fb6d2 03c2 0301") + fork(B("31c0"))
    use = B("f30f2c542420 03c2 c3")
    row, *bad = view(exe, path, body+use, [prep, prep[:3]+prep[8:], prep[:8]+prep[14:],
                                          prep[:-4]+B("f20f101f")], linkage=name)
    assert "Pill::insert(rbx,3,1,xmm3.f32)" in row, row
    assert all("Pill::insert(" not in line for line in bad), bad
    # CMOV can choose between two complete setters. Neither a partial
    # source nor a missing definition can license a named narrow slot.
    setups = [B("4889d9 "+values+" 85c0 410f45d2 41b801000000 f30f101f") for values in (
        "ba03000000 41ba05000000", "ba03000000 41b207", "ba03000000",
        "41ba05000000", "b203 41ba05000000", "ba03000000 458bd2")]
    for i, caller in enumerate(setups):
        row, = view(exe, path, body+use, [caller], linkage=name)
        assert ("Pill::insert(" in row) == (i == 0), (i, row)
        if i == 0:
            assert "Pill::insert(rbx,edx,1,xmm3.f32)" in row, row
    # An exact reload into another register is also a transport. Only
    # the ADDSS is a numeric consumer. CVTSI2SS consumes integer bytes.
    via = B("f30f10442420 0f57c9 f30f58c1 f30f2cd0 03c2 c3")
    row, = view(exe, path, body+via, [prep])
    assert "sub_1000(rbx,3,1,xmm3.f32)" in row, row
    partial = B("c644242101")
    for suffix in (partial+use, fork(partial, partial)+use, B("c6443c2100")+use,
                   B("488d442420 8808")+use, B("f20f2c542420 03c2 c3"),
                   B("f30f2a442420 f30f2cd0 03c2 c3")):
        row, = view(exe, path, body+suffix, [prep], linkage=name)
        assert "Pill::insert(" not in row, row
    # Keep exact home and private copies apart. A partial write at
    # the home offset cannot destroy the copy in this private frame.
    for mutation, ok in ((b"", True), (partial, True), (B("c644240901"), False)):
        target = (B("4883ec10")+body.replace(B("2420"), B("2408"))+mutation+
                  B("f30f2c542408 03c2 4883c410 c3"))
        row, = view(exe, path, target, [prep], linkage=name, target_unwind="01040100 04120000")
        assert ("Pill::insert(rbx,3,1,xmm3.f32)" in row) == ok, row
    wide = B("f20f115c2420")+body[6:]+B("f20f2c542420 03c2 c3")
    for spelling, ok in (("d", True), ("f", False)):
        row, = view(exe, path, wide, [prep[:-4]+B("f20f101f")], linkage=name[:-1]+spelling)
        assert ("Pill::insert(rbx,3,1,xmm3.f64)" in row) == ok, row


def real_spills(exe, path):
    # An untyped MOVD/Q reaches an x87 memory operand. The rare
    # branch uses a CRT errno pointer and must not be treated as
    # forwarding arbitrary leftover inputs to an unknown function.
    def check(expected, load="dd442440", bits=64, module="api-ms-win-crt-runtime-l1-1-0.dll",
              name="_errno", **kwargs):
        move, put = ("66490f7ec0", "660fd6442440") if bits == 64 else ("66410f7ec0", "660f7e442440")
        target = B("4883ec28 "+move+" 4485c2 ")+fork(B("31c0"))
        target += B(put+" "+load+" ddd8 85d2 740c ff15")
        target += struct.pack("<i", 0x2160-0x1000-len(target)-4)+B("c70022000000 4883c428 c3")
        entry = (0x1000+len(target)+15) & ~15
        prefix = B("4883ec28 0f28c6 ba04000000")
        pc = entry+len(prefix)
        caller = prefix+direct(0xe8, pc, 0x1000)+B("4883c428 c3")
        data, entries = program([target, caller])
        assert entries[1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, ["01040100 04420000"]*2)
        add_crt_import(data, module, name, **kwargs)
        path.write_bytes(data)
        rows = run(exe, path, [f"explain call:rva:{pc:x} 1", "explain entry"], mode="--session-compact")
        for row in rows:
            assert ("sub_1000(" in text(row)) == expected, (load, module, name, row)
            if expected:
                assert f"xmm0.f{bits}" in text(row), row

    check(True)
    check(True, module="msvcrt.dll")
    check(True, "d9442440", 32)
    check(False, "d9442440")  # 32-bit read of a 64-bit copy
    check(False, "df6c2440")  # FILD
    check(False, "db442440", 32)
    for bad in (dict(module="other.dll"), dict(name="errno"), dict(writable=True), dict(delayed=True)):
        check(False, **bad)


def record_transit(exe, path):
    # The substituted scope must expand to the very same named
    # types at both physical ordinals. The caller supplies those
    # unchanged registers, and the callee really consumes each byte.
    target = B("410fb6c0 0fb6d2 03c2 0301")+fork(B("31c0"))+B("f30f2cd3 03c2 c3")
    part = "_ZNK4demo4Part6insertENS_3DirENS_4ModeEf"

    def check(expected, parent="K4demo4Root", first="NS_3DirE", second="NS_4ModeE",
              adjust="4883c108", consume="833900", middle=""):
        name = "_ZN"+parent+"4callE"+first+second+"ff"
        start = (0x1000+len(target)+15) & ~15
        prefix = B("4883ec28 "+consume+" "+middle+" f30f105c2450 "+adjust)
        pc = start+len(prefix)
        body = prefix+direct(0xe8, pc, 0x1000)+B("83c001 4883c428 c3")
        data, entries = program([target, body, B("31c0 c3")])
        struct.pack_into("<I", data, 0x98+16, entries[-1])
        append_unwind(data, ["01000000", "01040100 04420000", "01000000"])
        struct.pack_into("<II", data, 0x8c, len(data), 2)
        strings = b""
        for ip, symbol in zip(entries[:2], (part, name)):
            data.extend(struct.pack("<IIIhHBB", 0, 4+len(strings), ip-0x1000, 1, 0x20, 2, 0))
            strings += symbol.encode()+b"\0"
        data.extend(struct.pack("<I", 4+len(strings))+strings)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        row, whole, repeat = run(exe, path, [query, f"explain {start:x}", query], mode="--session-compact")
        assert text(row) == text(repeat), (row, repeat)
        for result in (row, whole):
            assert ("demo::Part::insert(" in text(result)) == expected, (name, adjust, result)
        if expected:
            assert "entry.dl,entry.r8b,entry.slot5.f32" in text(row), row

    check(True)
    check(True, adjust="")
    check(True, first="N4demo3DirE")
    check(False, parent="K4fake4Root")
    check(False, parent="4demo4Root")
    check(False, first="NS_3MixE")
    check(False, first="NS9_3DirE")
    check(False, first="NS_4ModeE", second="NS_3DirE")
    check(False, consume="8901")
    for middle in ("b603", "0f45d3", "85ff 7405 ba00000000", "ffd0"):
        check(False, middle=middle)


def vector_slot_reuse(exe, path):
    fifth = "c7442420 07000000 "
    sixth = "c7442428 09000000 "
    setup = "4889d9 ba04000000 41b803000000 41b902000000"

    def call(code, stores=fifth):
        callee = B(code + " 0301 03c2 4401c0 4401c8 c3")
        entry = 0x1000 + (len(callee)+15)//16*16
        return pe_call(exe, path, [callee], stores+setup, slots=(0x1000, entry), frame=0x48)

    # A spill after a full same-width consumption remains visible as
    # a physical side effect, not an additional positional parameter.
    valid = "8b442428 f30f11642428"
    for code, stores, note in (
            (valid, fifth, "arg5 slot <- xmm4.lo32"),
            (valid, fifth+"0f57e4 ", "arg5 slot <- xmm4.lo32"),
            ("488b442428 f20f11642428", "48895c2420 ", "arg5 slot <- xmm4.lo64"),
            ("8b442428 8b442430 f30f116c2430", fifth+sixth, "arg6 slot <- xmm5.lo32")):
        row = call(code, stores)
        assert "sub_1000(" in row and note in row, row
    for code in ("f30f11642428 8b442428", "8b442428 488d4c2428 f30f11642428",
                 valid+" 8b442428", valid+" f30f58c4", "8b442428 f20f11642428",
                 "8b442428 f30f116c2428", "8b442428 f30f11642430",
                 "85c9 7404 "+valid):
        row = call(code)
        assert "sub_1000(" not in row and "slot <-" not in row, (code, row)


def saved_parent(exe, path):
    # The parent saved its second argument in its own home slot.
    # A store of the wrong incoming register is not that proof.
    writes = list(map(B, ["89542458", "48894c2450", "894c2458", "89542458 b901000000"]))
    for target, expected in (("b807000000 c3", [True, True, False, False]), ("c3", [False]*4)):
        rows = view(exe, path, B(target), writes, after=B("4889c3"))
        assert ["sub_1000()" in row for row in rows] == expected, rows
    # A parent can save a field of its own object or use a register
    # as one half of MUL. Only the corresponding condition consumes
    # the overflow or the original of an adjacent full-width copy.
    for setup, usable in (("895108", True), ("4989c0 4885c0 7401 90", True),
                          ("49f7e0 7001 90", True), ("4989c0 4885db 7401 90", False),
                          ("4989c0 4885c0 7401 90 41b002", False),
                          ("49f7e0 4885c9 7401 90", False), ("49f7e0", False)):
        for target in ("b807000000 c3", "c3"):
            row, = view(exe, path, B(target), [B(setup)], after=B("4889c3"))
            assert ("sub_1000()" in row) == (usable and target != "c3"), (setup, target, row)


def output_candidates(exe, path):
    # A returned write-only pointer may occupy RCX or the slot after
    # 'this'. Preserve the physical storage evidence in both cases.
    prefix = B("8b442428 01d0 4401c0 4401c8")
    for target, registers, result in (
            (prefix+B("8901 4889c8 c3"), REGS, "rcx"),
            (B("8b442428 0301 4401c0 4401c8 8902 4889d0 c3"), B("4889d9 4889fa")+REGS[8:], "rdx")):
        row, = view(exe, path, target, [VIA+registers])
        assert "sub_1000(" not in row and "[in mem32[rsp+32]=7]" in row, row
        assert f"/* sret? {result} */" in row, row
    for tail in ("4889c8",                         # no output write
                 "0301 8901 4889c8",               # consumes old value
                 "8901 034104 4889c8",             # another old field
                 "488d5108 0312 8901 4889c8",      # escape via offset
                 "8901",                           # scalar return
                 "85d2 7402 8901 4889c8",          # no store on one edge
                 "8901 4889c8 85d2 7403 4889d8"):   # distinct pointer
        row, = view(exe, path, prefix+B(tail+" c3"), [VIA+REGS])
        assert "sret?" not in row, (tail, row)


def guarded_reload(exe, path):
    # A sixth stack write can save a volatile register. The first
    # use on the ordinary result arm must reload it without intervening
    # stores, aliases, changes to the frame or a width mismatch.
    for suffix, good in (("4c8b542428", True), ("4c8b542428 90", True),
                         ("4c8b5c2428", False), ("448b542428", False),
                         ("4c89542428 4c8b542428", False), ("4c8b542420", False),
                         ("4883c408 4c8b542428 4883ec08", False)):
        body = B(suffix)
        after = B("85c0 74")+bytes([len(body)])+body
        row, = view(exe, path, LEAF, [VIA+REGS+B("4c89542428")], after=after)
        assert ("sub_1000(" in row) == good, (suffix, row)
        if good:
            assert "mem32[rsp+32]=7" in row, row
    guard = B("85ff 0f94c2 85f6 0f94c1 08ca")
    for prefix, suffix, good in ((b"", B("7501 90"), True),
                                 (B("ba03800000"), B("7501 90"), False),
                                 (b"", B("85db 7501 90"), False),
                                 (b"", b"", False)):
        row, = view(exe, path, B("b807000000 c3"), [prefix+guard+suffix], after=B("4889c3"))
        assert ("sub_1000()" in row) == good, (prefix, suffix, row)

    # A register-only consumer may have the same guarded continuation.
    # A copy of the result can precede its signed error check.
    full = B("4889d9 4889fa 41b803000000")
    target = B("488b01 4803c2 4401c0 c3")
    for suffix, good in (("85c0 7405 4c8b542420", True),
                         ("4889c3 85c0 7805 4c8b542420", True),
                         ("85c0 7405 4c8b5c2420", False),
                         ("85ff 7405 4c8b542420", False)):
        row, = view(exe, path, target, [full+B("4c89542420")], after=B(suffix))
        assert ("sub_1000(" in row) == good, (suffix, row)


def entry_reload(exe, path):
    # The original RCX passes through a private slot before this call.
    # The same ordinal must come back intact. RDX is still the untouched
    # entry value. Two other complete callers confirm the extent.
    target = B("488b01 4803c2 4401c0 85ff 7404 4889c8c3 31c0c3")
    save = B("48894c2420 85ff 7401 9090")
    reload = B("488b4c2420 4531c0")
    full = B("4889d9 4889fa 41b803000000")
    for count in range(3):
        row = view(exe, path, target, [save+reload]+[full]*count)[0]
        assert ("sub_1000(" in row) == (count == 2), (count, row)
        if count == 2:
            assert "mem64[rsp+32],entry.rdx,0" in row, row
    for before, after in (("4c89542420", ""), ("c644242401", ""),
                          ("", "41b901000000"), ("", "0fb6d2"),
                          ("", "4889f1"), ("", "c744242801000000")):
        row = view(exe, path, target, [save+B(before)+reload+B(after), full, full])[0]
        assert "sub_1000(" not in row, (before, after, row)


def addressed_slot(exe, path):
    # R8 transports the address of the first stack slot. The later
    # load in the wrapper is not itself proof: the helper could have
    # populated just that cell. Check for a genuine read before any
    # mutation, plus two independent caller preparations.
    def rows(child="498b00 c3", *, setup="", address="4c8d442470", n=2, extra=""):
        body = B("4154 57 56 53 4883ec28 4589c4 4889cf 4889d6 4c89cb "+setup+" "+address)
        end = B("4589e0 4889f9 4889f2 4989d9 ff13 488b442470 4883c428 5b 5e 5f 415c c3")
        helper = (0x1000+len(body)+len(end)+5+15) & ~15
        body += direct(0xe8, 0x1000+len(body), helper)+end
        caller = B("48897c2420 4889d9 4889f2 41b803000000 4d89e1 "+extra)
        return view(exe, path, body, [caller]*n, children=[B(child)],
                    target_unwind="01090500 0942 0530 0460 0370 02c0 0000")

    assert all("sub_1000(" in row and "mem64[rsp+32]=rdi" in row for row in rows())
    for child in ("418b00 c3", "498908 498b00 c3", "498b4008 c3", "31c0 c3",
                  "4989d0 498b00 c3", "4d85c0 0f95c0 c3"):
        assert all("sub_1000(" not in row for row in rows(child)), child
    for opts in (dict(n=1), dict(setup="4889442470"), dict(setup="c644247100"),
                 dict(address="4c8d442471"), dict(address="4c8d442478"),
                 dict(extra="48897c2428")):
        assert all("sub_1000(" not in row for row in rows(**opts)), opts


def local_literals(exe, path):
    # Initialization of an unrelated object can separate integer
    # setters from a consumer by an entire long basic block.
    target = B("8d0411 c3")
    for mid, expected in (("", "250,4"), ("b934120000", "0x1234,4"),
                          ("b108", "ecx,4"), ("0f44cf", "ecx,4"),
                          ("85ff 7405 b90a000000", "ecx,edx"), ("ff5308", "ecx,edx")):
        setup = B("b9fa000000 ba04000000")+B("89770c")*68+B(mid+" 89770c")
        row, = view(exe, path, target, [setup])
        assert f"sub_1000({expected})" in row, (mid, row)
    # A checked frame teardown before an indirect exit permits the
    # same local values in the whole body as in the focused call.
    # Without it the focused path annotation remains separate.
    for end, good in (("4883c448 48ffe0", True), ("48ffe0", False)):
        setup = B("b9fa000000 ba04000000")+B("89770c")*4
        row, = view(exe, path, target, [setup], frame=(*FRAME[:2], B(end)))
        full, = run(exe, path, ["explain entry 256"], mode="--session-compact")
        value = "sub_1000(ecx=250,edx=4)"
        assert (value in row) == (value in text(full)) == good, (row, full)
        assert "unresolved indirect jump" in full["scope"], full


def independent_address(exe, path):
    # Splitting an independent LEA into multiply and add keeps it
    # independent of this frame. A stack-derived register or a load
    # after the pointer escaped must still defeat the inference.
    for setup, trusted in (("486bc610 4801f8 8918", True),
                           ("486bc610 480307 8918", True),
                           ("8b06 2b4604 4898 480fafc7 4801f0 8918", True),
                           ("8b06 2b4604 4898 488d0487 8918", True),
                           ("8b36 8d04b500000000 4898 8918", True),
                           ("8b06 f7d8 83c005 4898 8918", True),
                           ("8b06 85c0 0f95c0 0fb6c0 4898 8918", True),
                           ("89e0 4898 8918", False),
                           ("8d442420 4898 8918", False),
                           ("8d442420 f7d8 f7d8 4898 8918", False),
                           ("8d442420 85c0 0f95c0 4898 8918", False),
                           ("8d742420 8d04b500000000 4898 8918", False),
                           ("8d742420 87c6 4898 8918", False),
                           ("8d742420 b803000000 0f45c6 4898 8918", False),
                           ("8d742420 89742430 8b442430 4898 8918", False),
                           ("488d742420 4889742430 8b442430 4898 8918", False),
                           ("488d742420 89f0 4898 8918", False),
                           ("89d2 4c6bc210 4c0307 4c894108 488b06 0f100f 0f1108", True),
                           ("4889e2 89d2 4c6bc210 4c0307 4c894108 488b06 0f100f 0f1108", False),
                           ("488d7c2420 486bc610 4801f8 8918", False),
                           ("488d7c2420 486bc701 8918", False),
                           ("488d5c2420 48891f 486bc610 480307 8918", False)):
        row, = view(exe, path, B("b807000000 c3"), [B(setup)], after=B("4889c3"))
        assert ("sub_1000()" in row) == trusted, (setup, row)


def empty_results(exe, path):
    # XCHG stores RAX before replacing it. Exchanging two registers
    # does not provide an independent memory use of that result.
    target = B("b807000000 c3")
    for after, consumes in (("488703", True), ("4887d8", False), ("4887cb", False)):
        row, = view(exe, path, target, [B("48894c2428")], after=B(after))
        assert ("sub_1000()" in row) == consumes, (after, row)
    # A stale ordinal from one predecessor cannot be discarded for
    # an anonymous function or an optional member receiver.
    frame = B("53 4883ec20"), "01050200 0532 0130", B("4883c420 5b c3")
    stale = fork(B("4889f9")) + fork(B("90"))
    for name in ("_Z6insertv", "_ZN4Pill6insertEv", ""):
        rows = view(exe, path, target, [stale, stale+B("4889f9")],
                    after=B("4889c3"), frame=frame, linkage=name)
        for i, row in enumerate(rows):
            assert ("insert()" in row or "sub_1000()" in row) == (not i and name == "_Z6insertv"), rows


def unframed_getters(exe, path):
    # Even an exact unwind extent does not turn an otherwise empty
    # return (or an AL/AX update) into an independently defined getter.
    for guard in ("", "85d2 7405"):
        for leaf, valid in (("c3", False), ("90 c3", False), ("b007 c3", False),
                            ("66b80700 c3", False), ("b807000000 c3", True),
                            ("31c0 b007 c3", True)):
            head = B("4883ec28 "+guard)
            pc = 0x1010+len(head)
            caller = head+direct(0xe8, pc, 0x1000)+B("4883c428 c3")
            data, entries = program([B(leaf), caller])
            assert entries == [0x1000, 0x1010]
            struct.pack_into("<I", data, 0x98+16, entries[1])
            append_unwind(data, ["01000000", "01040100 04420000"])
            path.write_bytes(data)
            jobs = [f"explain call:rva:{pc:x} 1", "explain entry 32"]
            for result in run(exe, path, jobs+jobs[:1], mode="--session-compact"):
                assert ("sub_1000()" in text(result)) == valid, (guard, leaf, result)

    # No unwind record on the helper. A prior temporary reaches its
    # own consumer in the caller, before the conditional call edge.
    def check(target, setup="488b13 488913 85ff740190"):
        caller = B("4883ec28 "+setup)
        entry = 0x1020
        pc = entry+len(caller)
        caller += direct(0xe8, pc, 0x1010)+B("4889c3 4883c428 c3")
        data, entries = program([B("c3"), B(target), caller])
        assert entries[-1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, ["01000000", "01000000", "01040100 04420000"])
        table, = struct.unpack_from("<I", data, 0x98+240+40+20)
        data[table+12:table+24] = data[table+24:table+36]
        struct.pack_into("<I", data, 0x98+140, 24)
        path.write_bytes(data)
        answer, full = run(exe, path, [f"explain call:rva:{pc:x} 1", "explain entry 32"], mode="--session-compact")
        assert ("sub_1010()" in text(answer)) == ("sub_1010()" in text(full)), (answer, full)
        return "sub_1010()" in text(answer)

    for getter in ("b807000000 c3", "488d0500000000 c3"):
        assert check(getter)
        assert not check(getter, setup="31c9")
    for bad in ("8b01 c3", "b007 c3", "c3", "488b442428 c3", "488b05f9ffffff ffe0"):
        assert not check(bad), bad

    compare = B("89c2 6685d2 0f44f8")
    for setup, valid in ((compare, True), (fork(compare), True),
                         (fork(compare, B("ba02000000")), False),
                         (compare+B("b201"), False)):
        row, = view(exe, path, B("b807000000 c3"), [setup], after=B("4889c3"))
        assert ("sub_1000()" in row) == valid, (setup, row)


def indexed_frame(exe, path):
    # The unsigned guard constrains an induction variable before a
    # scaled frame read. An independent audit is required here because
    # the caller still has a compared temporary in an argument register.
    def check(*, init="31db", cond="77", cap=1, off=24, rep=2, df="", jump=0x75):
        body = B("57 53 4883ec48 "+init)
        body += B("488d7c2420 b9")+struct.pack("<I", rep)+B("31c0 "+df+" f3ab fc")
        test = B("8d43fe 83f8")+bytes([cap])+B(cond+" 04 8b449c")+bytes([off])+B("48ffc3 4883fb04")
        body += test+bytes([jump, 256-len(test)-2])+B("b807000000 4883c448 5b 5f c3")
        row, = view(exe, path, body, [B("89c2 6685d2 0f44f8")], after=B("4889c3"),
                    target_unwind="01060300 0682 0230 0170 0000")
        return "sub_1000()" in row

    assert check()
    for bad in (dict(init="6631db"), dict(cond="7f"), dict(cap=20), dict(off=88),
                dict(rep=24), dict(df="fd", rep=10), dict(jump=0x74)):
        assert not check(**bad), bad

    # SETG AL bounds an index only with a fully cleared high part.
    # Both the low and high element must be inside the private frame.
    def flag(init="31c0", setcc="0f9fc0", off=24, op="894484"):
        body = (B("4883ec28 "+init+" 85db "+setcc+" "+op)+bytes([off])+
                B("b807000000 4883c428 c3"))
        row, = view(exe, path, body, [B("ffd3")], after=B("4889c3"),
                    target_unwind="01040100 04420000")
        return "sub_1000()" in row

    assert flag() and flag(op="8b4484") and flag(off=32)
    for bad in (dict(init="6631c0"), dict(init="b000"), dict(setcc="0f9fc4"), dict(off=33),
                dict(setcc="0f9fc0 b401"), dict(setcc="0f9fc0 0f45c3")):
        assert not flag(**bad), bad


def fixed_stack_import(exe, path):
    # Four new GPR values alone cannot rule out relayed XMM lanes
    # across an unknown provider. All stack positions of the verified
    # contract must fit below the saved return address as well.
    def check(*, room=72, provider="USER32.dll", forward=False, **options):
        wrapper = B("4883ec")+bytes([room])+B("31c9 31d2 4531c0")
        if not forward:
            wrapper += B("4531c9")
        if room >= 48:
            wrapper += B("c744242008000000 c744242800000000")
        wrapper += B("ff15")+struct.pack("<i", 0x2160-0x1000-len(wrapper)-6)+B("4883c4")+bytes([room])+B("c3")
        entry = (0x1000+len(wrapper)+15) & ~15
        caller = B("4883ec28 ffd3")
        pc = entry+len(caller)
        caller += direct(0xe8, pc, 0x1000)+B("4889c3 4883c428 c3")
        data, entries = program([wrapper, caller])
        assert entries[-1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, [f"01040100 04{(room//8-1)*16+2:02x}0000", "01040100 04420000"])
        add_crt_import(data, provider, "ToUnicode", **options)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        one, full, repeat = run(exe, path, [query, "explain entry 32", query], mode="--session-compact")
        assert text(one) == text(repeat), (one, repeat)
        assert ("sub_1000()" in text(one)) == ("sub_1000()" in text(full)), (one, full)
        return "sub_1000()" in text(one)

    assert check()
    for bad in (dict(room=40), dict(provider="plugin.dll"), dict(forward=True),
                dict(writable=True), dict(delayed=True)):
        assert not check(**bad), bad


def zero_wrapper(exe, path):
    # Only a fixed provider contract rules out onward transmission of
    # the incoming RDX, R8, R9 and XMM registers. Try with and without
    # an initial spill of the outer function's own second argument.
    head = B("4883ec38 488d4c2420")
    tail = B("488b442420 4883c438 c3")
    wrapper = head+B("ff15")+struct.pack("<i", 0x2160-0x1000-len(head)-6)+tail
    for save in (b"", B("89542438")):
        pc = 0x1024+len(save)
        caller = B("4883ec28")+save+direct(0xe8, pc, 0x1000)+B("4889c3 4883c428 c3")
        for module, options in (("KERNEL32.dll", {}), ("plugin.dll", {}),
                                ("kernel32.dll", {"writable": True}), ("kernel32.dll", {"delayed": True})):
            data, entries = program([wrapper, caller])
            assert entries == [0x1000, 0x1020]
            struct.pack_into("<I", data, 0x98+16, entries[1])
            append_unwind(data, ["01040100 04620000", "01040100 04420000"])
            add_crt_import(data, module, "QueryPerformanceCounter", **options)
            path.write_bytes(data)
            answer, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
            assert ("sub_1000()" in text(answer)) == (module == "KERNEL32.dll"), (module, options, answer)


def guarded_import(exe, path):
    # Both exits provide either an authenticated allocation or zero.
    # R8, R9 and XMM are live on entry and have no consumer. The
    # caller preserves an unrelated entry parameter across this call.
    def check(head="4885c9 7409 4885d2", fallback="31c0 c3", provider="msvcrt.dll",
              tail=0x1060, **options):
        wrapper = B("4883ec28 b90c000000 ba11000000")+direct(0xe8, 0x100e, 0x1040)+B("4883c428 c3")
        caller = B("4883ec28 48894c2430")+direct(0xe8, 0x1029, 0x1000)+B("4889c3 4883c428 c3")
        guard = B(head+" 0f85")+struct.pack("<i", tail-0x104e)+B(fallback)
        thunk = B("ff25")+struct.pack("<i", 0x2160-0x1066)
        data, entries = program([wrapper, caller, guard, thunk])
        assert entries == [0x1000, 0x1020, 0x1040, 0x1060]
        struct.pack_into("<I", data, 0x98+16, entries[1])
        struct.pack_into("<I", data, 0x98+140, 24)
        append_unwind(data, ["01040100 04420000"]*2)
        add_crt_import(data, provider, "calloc", **options)
        path.write_bytes(data)
        query = "explain call:rva:1029 1"
        row, full = run(exe, path, [query, "explain entry 32"], mode="--session-compact")
        assert ("sub_1000()" in text(row)) == ("sub_1000()" in text(full)), (row, full)
        return "sub_1000()" in text(row)

    assert check()
    for bad in (dict(head="4885c9 7409 4d85c0"), dict(fallback="89f0 c3"), dict(provider="wrong.dll"),
                dict(tail=0x1061), dict(head="4885c9 740a 4885d2"), dict(writable=True), dict(delayed=True)):
        assert not check(**bad), bad


def retained_import(exe, path):
    # The target itself may live in a preserved register. Its exact
    # loader slot, every incoming edge, the ABI across the first call
    # and the provider's address width must all agree.
    def check(*, provider="user32.dll", symbol="GetKeyState", skip=False,
              middle="", use="ffd3", setup="b911000000", **options):
        body = B("53 4883ec20") + (B("85ff 7407") if skip else b"")
        body += B("488b1d")+struct.pack("<i", 0x2160-0x1000-len(body)-7)
        body += B(middle+" b910000000 "+use+" "+setup+" "+use+" 0fbfc0 4883c420 5b c3")
        entry = (0x1000+len(body)+15) & ~15
        caller = B("4883ec28 48894c2430")
        pc = entry+len(caller)
        caller += direct(0xe8, pc, 0x1000)+B("4889c3 4883c428 c3")
        data, entries = program([body, caller])
        assert entries[-1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, ["01050200 0532 0130", "01040100 04420000"])
        add_crt_import(data, provider, symbol, **options)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        answer, full, repeat = run(exe, path, [query, "explain entry 32", query], mode="--session-compact")
        assert text(answer) == text(repeat), (answer, repeat)
        assert ("sub_1000()" in text(answer)) == ("sub_1000()" in text(full)), (answer, full)
        return "sub_1000()" in text(answer)

    assert check()
    assert check(use="4989db 41ffd3")
    assert check(provider="KERNEL32.dll", symbol="CloseHandle")
    for bad in (dict(provider="other.dll"), dict(symbol="Other"), dict(writable=True),
                dict(delayed=True), dict(skip=True), dict(middle="b301"),
                dict(middle="85ff 7403 4889f3"), dict(middle="480f45df"),
                dict(middle="4887df"), dict(middle="ff5710"), dict(use="4189db 41ffd3")):
        assert not check(**bad), bad


def allocation_result(exe, path):
    # Two ordinary imports share one provider. An exact RAX -> RBX
    # -> RAX chain can survive the second call (free(NULL)). A partial
    # write or one conflicting arm cannot prove the same result.
    def inspect(*, provider="msvcrt.dll", symbol="calloc", tail=False, middle="", writable=False,
                save="48894c2430", use="4889c3"):
        body = B("ba10000000 b901000000")
        if tail:
            body += B("ff25")+struct.pack("<i", 0x2160-0x1000-len(body)-6)
        else:
            body = B("53 4883ec20")+body
            body += B("ff15")+struct.pack("<i", 0x2160-0x1000-len(body)-6)
            branch = B("4889c3 4885c0 7409 31c9 90 ff15")
            body += branch+struct.pack("<i", 0x2168-0x1000-len(body)-len(branch)-4)
            body += B(middle+" 4889d8 4883c420 5b c3")
        entry = (0x1000+len(body)+15) & ~15
        caller = B("4883ec28 "+save)
        pc = entry+len(caller)
        caller += direct(0xe8, pc, 0x1000)+B(use+" 4883c428 c3")
        data, entries = program([body, caller])
        assert entry == entries[-1]
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, ["01000000" if tail else "01050200 0532 0130", "01040100 04420000"])
        add_crt_import(data, provider, symbol, writable=writable)
        section = 0x98+240+40
        file, = struct.unpack_from("<I", data, section+20)
        struct.pack_into("<I", data, file+0x10c, 0x2178)
        struct.pack_into("<Q", data, file+0x148, 0x21e0)
        struct.pack_into("<QQ", data, file+0x168, 0x21e0, 0)
        struct.pack_into("<24s", data, file+0x178, provider.encode())
        struct.pack_into("<H16s", data, file+0x1e0, 0, b"free")
        path.write_bytes(data)
        rows = run(exe, path, [f"explain call:rva:{pc:x} 1", "explain entry 128"], mode="--session-compact")
        assert ("sub_1000()" in text(rows[0])) == ("sub_1000()" in text(rows[1])), rows
        return "sub_1000()" in text(rows[0])

    assert inspect()
    assert inspect(tail=True)
    for bad in (dict(provider="plugin.dll"), dict(middle="b301"), dict(middle="85f6 7403 4889f3"),
                dict(middle="ff5310"), dict(symbol="memcpy"), dict(writable=True),
                dict(use="31c0"), dict(save="48894c2420")):
        assert not inspect(**bad), bad


def zero_boundary(exe, path):
    # The entry reads neither bank and passes two new integers to
    # a direct helper. Its second helper eventually calls a pointer.
    # A single anonymous caller cannot resolve that indirect edge.
    # A verified external return can exclude the residual positions
    # *at this site*, only after checking the direct chain as well.
    info = "01040100 04420000"
    start, end = B("4883ec28"), B("4883c428 c3")
    first = start+B("31c9 31d2")
    first += direct(0xe8, 0x1000+len(first), 0x1020)+B("b807000000")+end

    def check(*, provider="msvcrt.dll", name="getenv", via=False, extra="", consume="",
              last="89c8 03c2 ff5310", bypass=False, result="", middle_use="", **options):
        middle = start+B(consume)
        middle += direct(0xe8, 0x1020+len(middle), 0x1040)+B(middle_use)+end
        bodies = [body.ljust(32, b"\xcc") for body in (first, middle, start+B(last)+end)]
        if via:
            bodies.append(B("ff25")+struct.pack("<i", 0x2160-0x1066))
        entry = 0x1070 if via else 0x1060
        caller = start+B("41b801000000 41b902000000 4889d9")
        if bypass:
            caller += B("85db")+bytes([0x74, 5 if via else 6])
        site = entry+len(caller)
        caller += direct(0xe8, site, 0x1060) if via else B("ff15")+struct.pack("<i", 0x2160-site-6)
        caller += B(extra)
        pc = entry+len(caller)
        bodies.append(caller+direct(0xe8, pc, 0x1000)+B(result)+end)
        data, entries = program(bodies)
        assert entries[-1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, [info]*3+(["01000000"] if via else [])+[info])
        add_crt_import(data, provider, name, **options)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        row, full, repeat = run(exe, path, [query, "explain entry 32", query], mode="--session-compact")
        assert text(row) == text(repeat), (row, repeat)
        assert ("sub_1000()" in text(row)) == ("sub_1000()" in text(full)), (row, full)
        return "sub_1000()" in text(row)

    for direct_thunk in (True, False):
        assert check(via=direct_thunk)
        for bad in (dict(provider="local.dll"), dict(name="free"), dict(writable=True),
                    dict(delayed=True), dict(bypass=True), dict(extra="41b805000000 ff5310"),
                    dict(extra="ff5310"), dict(consume="4401c1"), dict(last="ff5310"),
                    dict(last="89c8 03c2 4401c0 ff5310")):
            assert not check(via=direct_thunk, **bad), (direct_thunk, bad)

    # The last helper can return with an untouched XMM0. Only its
    # full accumulator definition and the use in the immediate parent
    # distinguish it from a possible scalar identity on that arm.
    conditional = "89c8 03c2 85d2 7403 ff5310 "
    good = dict(last=conditional+"b802000000", result="89c3", middle_use="85c0 b801000000")
    assert check(**good)
    assert check(**(good | dict(result="897c2420 89442418")))
    for bad in (dict(result=""), dict(middle_use="31c0"), dict(middle_use="b801000000"),
                dict(middle_use="85c0"), dict(result="89c3 f30f58c1"), dict(result="31c0 89442418"),
                dict(last=conditional+"b001"), dict(last=conditional+"c3")):
        assert not check(**(good | bad)), bad


def framed_elf(entries):
    # No ELF names, section headers or process entry. Only exact GNU
    # unwind extents identify the ordinary calls and tail targets.
    data = elf(0)
    struct.pack_into("<Q", data, 24, 0)
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHHH", data, 56, 4, 0, 0, 0)
    struct.pack_into("<QQ", data, 64+56+32, 0x200, 0x200)
    struct.pack_into("<QQQ", data, 64+2*56+8, 0x400, 0x2000, 0x2000)
    struct.pack_into("<QQ", data, 64+2*56+32, 0x200, 0x200)
    cie = 12+8*len(entries)
    struct.pack_into("<IIQQQQQQ", data, 64+3*56, 0x6474e550, 4, 0x400, 0x2000, 0x2000, cie, cie, 4)
    struct.pack_into("<IiI", data, 0x400, 0x3b031b01, cie-4, len(entries))
    struct.pack_into("<II12s", data, 0x400+cie, 16, 0, B("01 7a 52 00 01 78 10 01 1b"))
    for i, (entry, code) in enumerate(sorted(entries.items())):
        ofs = 0x200+entry-0x1000
        data[ofs:ofs+len(code)] = code
        fde = cie+20*(1+i)
        struct.pack_into("<ii", data, 0x40c+8*i, entry-0x2000, fde)
        struct.pack_into("<IIiiI", data, 0x400+fde, 16, fde+4-cie, entry-(0x2008+fde), len(code), 0)
    return data


def sysv(exe, path):
    def invoke(callee, head="4883ec08", end="4883c408 c3", extra=None):
        site = 0x1000+len(B(head))
        caller = B(head)+direct(0xe8, site, 0x1080)+B(end)
        path.write_bytes(framed_elf({0x1000: caller, 0x1080: B(callee), **(extra or {})}))
        commands = ["explain 1000 256", f"explain call:rva:{site:x} 1", "function-asm 1000 256"]
        full, focus, listing, again = run(exe, path, commands+commands[:1], mode="--session-compact")
        assert text(full) == text(again) and "sub_1080(" not in text(listing), (full, listing)
        assert ("sub_1080(" in text(full)) == ("sub_1080(" in text(focus)), (full, focus)
        return text(full)

    assert "sub_1080()" in invoke("b807000000 c3")
    for target in ("c3", "b007 c3", "0f2907 c3", "f30f58c2 c3"):
        assert "sub_1080(" not in invoke(target), target
    assert "sub_1080(" not in invoke("b807000000 c3", "4883ec08 bf01000000")
    assert "sub_1080(rdi,xmm0.f32,xmm1.f32)" in invoke("4889f8 f30f58c1 c3")
    assert "sub_1080(xmm0.f64,xmm1.f64)" in invoke("f20f58c8 0f28c1 c3")
    # A later packed store really does demand the upper lanes.
    assert "sub_1080(" not in invoke("f20f58c8 0f28c1 0f2907 c3")

    six = "4889f8 4801f0 4801d0 4801c8 4c01c0 4c01c8 "
    stack = six+"4803442408 c3"
    for head, good in (("6a07", True), ("4883ec08 48c7042407000000", True),
                       ("4883ec08 c7042407000000", False), ("4883ec08", False)):
        row = invoke(stack, head)
        assert ("sub_1080(" in row) == good, (head, row)
        if good:
            assert "rdi,rsi,rdx,rcx,r8,r9,mem64[rsp]" in row, row

    def cycle(entry, other):
        root = B("4885ff 7408 48ffcf")
        return root+direct(0xe9, entry+len(root), other)+B("4889f0 c3")

    pair = {a: cycle(a, b) for a, b in ((0x1080, 0x10c0), (0x10c0, 0x1080))}
    assert "sub_1080(rdi,rsi)" in invoke(pair[0x1080].hex(), extra=pair)
    a, b = run(exe, path, ["explain 1080 32", "explain 10c0 32"], mode="--session-compact")
    assert "tail sub_10c0(rdi,rsi)" in text(a) and "tail sub_1080(rdi,rsi)" in text(b), (a, b)
    # An SCC with no returning base case must not bootstrap a signature.
    assert "sub_1080(" not in invoke("e93b000000", extra={0x10c0: direct(0xe9, 0x10c0, 0x1080)})

    # SysV saves a whole argument bank conditionally. The branch on
    # AL supplies an upper bound. Only later reads of saved cells count.
    def area(save="488975d8", extra="", gate="84c07408", reload="f20f5845e0 f20f5845f0"):
        return ("55 4889e5 4883ec30 "+save+" "+gate+" 0f2945e0 0f294df0 "+extra+
                " 89f8 480345d8 660fefc0 "+reload+" c9 c3")

    al2 = "4883ec08 b002"
    expected = "sub_1080(edi,rsi,xmm0.f64,xmm1.f64)"
    for extra in ("", "c645f800"):
        row = invoke(area(extra=extra), al2)
        assert expected in row and "al=2" in row, row
    for head in ("4883ec08", "4883ec08 b001", "4883ec08 b003", al2+" b009", al2+" 89d8"):
        assert "sub_1080(" not in invoke(area(), head), head
    for bad in (dict(extra="c645f100"), dict(extra="85ff740190"),
                dict(gate="84c07407"), dict(reload="f20f5845e0")):
        assert "sub_1080(" not in invoke(area(**bad), al2), bad
    row = invoke(area(extra="85ff740190"), "4883ec08 bf04000000 b002")
    assert "sub_1080(" in row and "al=2" in row, row
    row = invoke(area(save="488955d8"), al2)
    assert "sub_1080(" not in row and "[in edi,rdx,xmm0.f64,xmm1.f64]" in row, row
    no_vectors = "4883ec08 31c0"
    row = invoke(area(reload=""), no_vectors)
    assert "sub_1080(edi,rsi)" in row and "al=0" in row, row
    assert "sub_1080(" not in invoke(area(), no_vectors)
    # Legacy scalar conversion uses a narrow destination operand even
    # though its physical register is a full XMM.
    row = invoke(area().replace("89f8 480345d8", "89f8 f2480f2a4dd8"), al2)
    assert expected in row, row
    for save, consume, valid in (
            ("c5f82945e0 c5f8294df0", "c5f957c0 c5fb5845e0 c5fb5845f0", True),
            ("62f17c082945fe 62f17c08294dff", "62f1fd0857c0 62f1ff085845fc 62f1ff085845fe", True),
            ("62f17c092945fe 62f17c08294dff", "62f1fd0857c0 62f1ff085845fc 62f1ff085845fe", False),
            ("62f17c082945fe 62f17c08294dff", "62f1fd0857c0 62f1ff095845fc 62f1ff085845fe", False)):
        body = (f"55 4889e5 4883ec30 488975d8 84c074{len(B(save)):02x} "+save+
                " 89f8 480345d8 "+consume+" c5f877 c9 c3")
        row = invoke(body, al2)
        assert (expected in row) == valid, (body, row)
    # A physical hole also stays open outside the variadic path.
    row = invoke("4889f8 4801d0 c3")
    assert "sub_1080(" not in row and "[in rdi,rdx]" in row, row
    row = invoke("4889f8 4801d0 c3", "4883ec08 488d7301 90")
    assert "sub_1080(" not in row and "[in rdi,rdx]" in row, row


def sysv_imports(exe, path):
    # The same PLT or GOT spelling is insufficient when the binding
    # is weak, duplicated, unversioned, or from another provider.
    for indirect in (False, True):
        tail = B("ff15")+struct.pack("<i", 0x32e0-0x1007) if indirect else direct(0xe8, 0x1001, 0x1050)
        caller = B("53")+tail+B("5b c3")
        for options in ({}, {"soname": "invoice.so"}, {"info": 0x22}, {"defined": True},
                        {"missing": True}, {"version": "GLIBC_2.4"}, {"version_id": 1}):
            data = invoice(name="memcpy", indirect=indirect, **{"version": "GLIBC_2.14", **options})
            data[0x200:0x200+len(caller)] = caller
            struct.pack_into("<Q", data, 0x518+16, len(caller))
            path.write_bytes(data)
            answer, listing = run(exe, path, ["explain 1000 32", "function-asm 1000 32"], mode="--session-compact")
            line = text(answer)
            assert ("(rdi,rsi,rdx)" in line) == (not options), (indirect, options, line)
            if not options:
                assert "got:memcpy" in line and (indirect or "sub_1050(" in line), line
            assert "(rdi,rsi,rdx)" not in text(listing), listing


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"calls.dll"
        exchanges(exe, path)
        preservation(exe, path)
        forwarded_bank(exe, path)
        forwarded_scratch(exe, path)
        terminal_bank(exe, path)
        terminal_sources(exe, path)
        incoming_prefix(exe, path)
        recursive_bank(exe, path)
        recursive_numeric(exe, path)
        scalar_continuations(exe, path)
        vector_banks(exe, path)
        scalar_spills(exe, path)
        classified_scalars(exe, path)
        declared_scalars(exe, path)
        scalar_copy(exe, path)
        stack_scalar_relay(exe, path)
        return_alternatives(exe, path)
        restored_scalars(exe, path)
        shared_ctor(exe, path)
        member_transfers(exe, path)
        aligned_status(exe, path)
        real_spills(exe, path)
        record_transit(exe, path)
        vector_slot_reuse(exe, path)
        output_candidates(exe, path)
        guarded_reload(exe, path)
        entry_reload(exe, path)
        addressed_slot(exe, path)
        local_literals(exe, path)
        independent_address(exe, path)
        empty_results(exe, path)
        unframed_getters(exe, path)
        indexed_frame(exe, path)
        fixed_stack_import(exe, path)
        saved_parent(exe, path)
        zero_wrapper(exe, path)
        guarded_import(exe, path)
        retained_import(exe, path)
        zero_boundary(exe, path)
        allocation_result(exe, path)
        sysv(exe, path.with_suffix(".so"))
        sysv_imports(exe, path.with_suffix(".so"))
    print("[PASS] Win64 register exchanges, preserved leaves, SSE banks and SysV call evidence")
