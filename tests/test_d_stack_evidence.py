"""Physical stack evidence in x86-64 PE and ELF bodies. Never execute the fixtures."""

import struct
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import add_crt_import, append_unwind, direct
from test_native_query import program
from test_native_callsite import run, text
from test_native_stack_calls import B, FIFTH, LEAF, REGS, SIXTH, fork, view
from cli_views import session_row


# Preserve R13 and RDI in the caller's unwind record.
FRAME = (B("4155 57 4883ec48"), "01070300 0782 0370 02d0 0000", B("4883c448 5f 415d c3"))
GROUP = FIFTH + REGS
SAVE = B("4c896c2428")
ARMS = SAVE+B("4531ed"), SAVE+B("41bd01000000")


def table_read(exe, path, body):
    head = B("4883ec38 8b01 03c2 4401c0 4401c8 c744242c05000000 c744243406000000")
    row, = view(exe, path, head+body+B("4883c438 c3"), [GROUP], target_unwind="01040100 04620000")
    return "sub_1000(" in row


def private_index(exe, path):
    # Either arm can select the last private dword. The full scaled
    # interval must fit and cannot read part of a saved input pointer.
    def inspect(first, last, offset=0x24, save=b"", step=b""):
        branch = fork(B(first), B(last))
        load = B("8b4cd4")+bytes([offset])+B("01c8 03442460")
        return table_read(exe, path, save+branch+step+load)

    one, two, three = "ba01000000", "ba02000000", "ba03000000"
    for a, b in ((one, two), (two, one)):
        assert inspect(a, b)
        assert not inspect(a, b, offset=0x25)
        assert not inspect(a, b, save=B("48894c2430"))
        assert not inspect(a, b, step=B("ffc2"))
    for other in (three, "90", "b201", "48ba0100000001000000"):
        assert not inspect(one, other)
        assert not inspect(other, one)

    # A whole byte read can bound a later store even if the memory
    # contents are unknown. The last possible dword ends at the first
    # byte of the return address. Check the bound after every edit.
    def bounded_write(index="0fb611", displacement=0x28, extra=b""):
        head = B("4881ec28040000 8b01 03c2 4401c0 4401c8")
        store = B(index+"894494")+bytes([displacement])
        target = head+store+extra+B("03842450040000 4881c428040000 c3")
        row, = view(exe, path, target, [GROUP], target_unwind="01070200 07018500")
        return "sub_1000(" in row

    assert bounded_write()
    for bad in (dict(index="0fb711"), dict(index="0fb611 ffc2"), dict(displacement=0x29)):
        assert not bounded_write(**bad), bad
    # An earlier checked store does not authorize the next index.
    for unknown in (B("8b049c"), B("89849c50040000")):
        assert not bounded_write(extra=fork(unknown, B("90")))
        assert not bounded_write(extra=fork(B("90"), unknown))


def biased_indexes(exe, path):
    # The load consumes the fifth position only on the checked edge.
    # The compared dword cannot eliminate an unknown upper half.
    def checked(value="0fb611", address="448d52f4", test="4183fa01", before="", after="", rel=0xcc,
                arm=0x77, negate=False):
        body = B(after+" 448b5cd4")+bytes([rel])+B("4401d8 03442460")
        branch = bytes([arm ^ 1, 2, 0xeb, len(body)]) if negate else bytes([arm, len(body)])
        return B(value+address+before+test)+branch+body

    def biased(**kwargs):
        return table_read(exe, path, checked(**kwargs))

    # Two independently loaded indices in the same physical register
    # address the same cells through different comparison windows.
    for rel, ok in ((0xc4, True), (0xc5, False), (0xcc, False)):
        a, b = checked(), checked(address="448d52f3", rel=rel)
        assert table_read(exe, path, a+b) == ok
        assert table_read(exe, path, b+a) == ok

    for inverse in (False, True):
        assert biased(negate=inverse)
        assert biased(negate=inverse, test="4183fa02", arm=0x73)
        assert biased(negate=inverse, value="488b11", address="4c8d52f4", test="4983fa01")
        for bad in (dict(rel=0xcd), dict(value="488b11"), dict(address="67448d52f4"),
                    dict(value="8b11", address="448d520c"), dict(test="4183faff"),
                    dict(before="48ffc2"), dict(before="49ffc2"), dict(before="41b201"),
                    dict(after="48ffc2"), dict(after="b2ff")):
            assert not biased(negate=inverse, **bad), bad

    # The incoming loop index is independent of the byte range
    # initialized before each access. Validate both even when the
    # latch can narrow the set of actually visited elements.
    def latch(module="KERNEL32.dll", symbol="GetLastError", *, volatile=False, offset=0xe8,
              repeated=None, cap=1, cond=0x77,
              change="", step="48ffc3", limit=20):
        head = B("5753 4883ec38") + B("31c0" if volatile else "31db")
        access = B("8b4c84" if volatile else "8b4c9c") + bytes([offset])
        loop = B("c744242805000000 c744242c06000000")
        if repeated is not None:
            loop = B("488d7c2428 b9")+struct.pack("<I", repeated)+B("31c0 f3ab")
        loop += B("448d40f0" if volatile else "448d53f0")+B("4183fa")+bytes([cap, cond, 4])+access
        loop += B("ff15") + struct.pack("<i", 0x2160-0x1000-len(head)-len(loop)-6)
        loop += B("48ffc04883f8" if volatile else change+step+"4883fb") + bytes([limit])
        target = head + loop + B("75") + bytes([256-len(loop)-2]) + B("4883c438 5b5f c3")
        start = 0x1000 + ((len(target)+15) & -16)
        pc = start+4
        caller = B("4883ec28")+direct(0xe8, pc, 0x1000)+B("4883c428 c3")
        data, entries = program([target, caller])
        struct.pack_into("<I", data, 0x98+16, entries[1])
        append_unwind(data, ["01060300 0662 0230 0170 0000", "01040100 04420000"])
        add_crt_import(data, module, symbol)
        path.write_bytes(data)
        cmds = [f"explain call:rva:{pc:x} 1", f"explain {start:x} 128"]
        rows = [text(item) for item in run(exe, path, cmds+cmds[::-1], mode="--session")]
        assert rows[:2] == rows[2:][::-1], rows
        return rows[:2]

    for rows in (latch(), latch(repeated=2)):
        assert all("sub_1000()" in row for row in rows), rows
    for bad in (dict(module="other.dll"), dict(symbol="UnknownFn"), dict(volatile=True),
                dict(change="4889c3"), dict(step="4883c302", limit=21), dict(cond=0x7f),
                dict(offset=0xe9), dict(repeated=1), dict(cap=3, limit=18)):
        assert all("sub_1000()" not in row for row in latch(**bad)), bad


def named_locals(exe, path):
    from native_leaf_slots import named_charge
    from test_native_debug import indexed_frame
    file = path.with_suffix(".so")

    def case(first="893c24", second="89442404", *, before="", between="", after="",
             name=b"vat", overlap=False):
        data = named_charge(issue="duplicate")
        at = data.rindex(b"fee\0")
        data[at:at+3] = name
        if overlap:
            assert data[at+8:at+11] == B("029164")
            data[at+10] = 0x62  # CFA-30 overlaps two bytes of CFA-32.
        body = B("4883ec18 "+before+first+" 8d047f "+between+second+" 8b0424 03442404 "+after+" 4883c418 c3")
        assert len(body) <= 32
        # Update the symbol and declaration ranges together with the FDE.
        data = data.replace(struct.pack("<QI", 0x401020, 20), struct.pack("<QI", 0x401020, len(body)))
        data[0x220:0x220+len(body)] = body
        file.write_bytes(indexed_frame(data, len(body), bytes([0x44, 14, 32, 0x40+len(body)-5, 14, 8])))
        compact, full, raw, again = run(exe, file, ["explain 1020", "explain detail=full 1020",
                                                    "asm func:1020", "explain 1020"])
        assert compact == again and "fee" not in text(raw)
        return text(compact), text(full)

    for views, lhs, rhs in ((case(), "fee", "vat"), (case("897c2404", "890424"), "vat", "fee")):
        expected = [lhs+" = units", rhs+" = u32(units * 3)", "return u32(fee + vat)"]
        assert views[0].splitlines() == expected and views[1].splitlines() == [s+";" for s in expected], views

    # Ordinary instruction names may survive a failed expression proof.
    # Neither view may publish a partial set of source definitions.
    for compact, full in (case(name=b"fee"), case(overlap=True), case(second="89442402"),
                          case(after="c644240300"), case(between="6689442403"), case(before="8b1424"),
                          case(between="488d4c2404"), case(between="4989e0"), case(between="66894424ff"),
                          case(between="7504"), case(between="89442404")):
        assert "rsp" in compact and "return u32(fee + vat)" not in compact+full, (compact, full)


def saved_copies(exe, path):
    # The two arms meet just before RET. Every arm must restore the
    # same saved register, including when the frame stays visible.
    from test_native_frame import bill
    file = path.with_suffix(".so")

    def compact(code, hidden):
        file.write_bytes(bill(B(code)))
        cmds = ["explain 1000 40", "explain detail=full 1000 40", "asm func:1000 40", "explain 1000 40"]
        brief, full, raw, again = run(exe, file, cmds)
        assert brief == again and "rbx = order;" in text(full) and "mov rbx, rdi" in text(raw)
        row = text(brief)
        assert ("rbx=order" not in row) == hidden, (code, row)
        return row

    load = "488b4b08 "
    for call in ("", "e817000000 "):
        first = "53 4889fb "+call+load
        for left, right in (("5b", "5b"), ("5b", "90"), ("5d", "5b"), ("90", "5b")):
            body = compact(first+"85f6 7403 "+left+" eb01 "+right+" c3", left == right)
            if left == right:
                assert ("push rbx" in body) == (not call) and "order->line" in body

    # Same register but the wrong slot, or an overwritten byte of its
    # saved value, does not give a matching restore. A local below
    # the save is independent and remains visible.
    compact("5355 4889fb "+load+"5b5dc3", False)
    compact("53 4889fb "+load+"88542407 5bc3", False)
    compact("48895c24f8 4889fb 885424ff "+load+"488b5c24f8 c3", False)
    # After PUSH the first SysV stack argument starts at +16. The
    # return slot is not an ordinary incoming stack argument.
    compact("53 4889fb 488b442410 "+load+"5bc3", True)
    compact("53 4889fb 488b442408 "+load+"5bc3", False)
    computed = compact("5355 89f0 50 4889fb e813000000 "+load+"4883c408 5d5bc3", True)
    assert "push rax" in computed and "rsp+=8" in computed
    kept = compact("53 4883ec10 4889fb "+load+"89542404 4883c410 5bc3", True)
    assert "[rsp+4]=edx" in kept and "push rbx" in kept
    for start, end, hidden in (("f8", "f8", True), ("f8", "f0", False), ("80", "80", True),
                               ("fc", "fc", False), ("08", "08", False)):
        compact("48895c24"+start+" 4889fb "+load+"488b5c24"+end+" c3", hidden)


def frame_inputs(exe, path):
    # A matched declaration cannot justify hiding a SysV save when
    # the callee may still observe the original nonvolatile input.
    from test_native_frame import bill
    file = path.with_suffix(".so")
    caller = B("53 55 50 4889fb e815000000 488b4b08 4883c408 5d5b c3")
    for move in ("488bdf", "89fb90", "0fbcdf", "0fbddf", "0f44df", "668bdf"):
        data = bill(caller)
        data[0x220:0x229] = B("53 "+move+" 8bc3 90 5bc3")
        file.write_bytes(data)
        body, asm, again = run(exe, file, ["explain 1000", "asm func:1000", "explain 1000"])
        assert body == again and "mov rbx, rdi" in text(asm), (body, asm, again)
        # BSF/BSR leave the register undefined on a zero source.
        assert ("rbx=order" in text(body)) == (move not in ("488bdf", "89fb90")), (move, body)

    # X64 fixed offsets are valid only before the first escaped address,
    # indexed bit string, implicit stack change or partially aliased input.
    decl = "1000 u32 f(u32 a, u32 b, u32 c, u32 d, u32 price)\n"
    for op in ("4889442420", "66448944244e", "4889642420", "0fa30c24",
               "66448944244f", "4889e5", "9c", "678b0424", "654889442420"):
        path.write_bytes(program([B("53 4883ec20 "+op+" 8b442450 4883c420 5b c3")])[0])
        views = run(exe, path, ["explain 1000", "explain detail=full 1000", "asm func:1000"], decl)
        assert "price" not in text(views[2])
        for row in views[:2]:
            assert ("price" in text(row)) == (op in ("4889442420", "66448944244e")), (op, row)


def joined_declarations(exe, path):
    """A typed stack value needs its original bytes on every predecessor."""
    from test_native_elf import image as elf_image
    head, reads, tail = B("4883ec28"), B("8b442450 488b542458"), B("4883c428 c3")
    unwind = "01040100 04420000"
    cases, bodies, records = [], [], []

    def add(body, names, proof=unwind):
        cases.append((len(bodies), names))
        bodies.append(head + body + tail)
        records.append(proof)

    # Offset 80 holds four bytes, 88 holds eight. Check both orders of
    # the predecessor with a store, including the adjacent padding.
    for op, names in (("4889442420", 3), ("c644244f01", 3), ("c644245301", 2),
                      ("c644245401", 3), ("c644245f01", 1), ("f30f7f442449", 0),
                      ("488d4c2450", 0), ("4889e1", 0), ("890a", 0)):
        for branch in ("74", "75"):
            add(B("85c9 "+branch)+bytes([len(B(op))])+B(op)+reads, names)
    add(B("890a")+reads, 0)  # the generic pointer could alias either slot
    add(B("85c9740190")+reads, 0, "01040100 04320000")  # unwind amount differs
    add(reads+B("ffc9 75f3"), 3)
    add(reads+B("c644245301 ffc9 75ee"), 2)  # back edge damages the earlier read
    for prefix in (b"", B("85c9740190")):
        add(prefix+b"\x90"*192+reads*5, 3)
    for callee, names in (("8d4101c3", 3), ("4889442408c3", 3), ("c644245b01c3", 0),
                          ("894908c3", 0), ("ffd0c3", 0)):
        # This 27-byte caller's child always starts at the next 16-byte boundary.
        add(B("85c97405")+direct(0xe8, 8, 32)+reads, names)
        bodies.append(B(callee))
        records.append("01000000")
    data, entries = program(bodies)
    append_unwind(data, records)
    path.write_bytes(data)
    signature = " u32 settle{}(u32 id, u32 qty, u32 fee, u32 tax, u32 amount, Order* item)\n"
    decl = "".join(f"{entries[i]:x}"+signature.format(i) for i, _ in cases)
    for mode in ("--session=full", "--session"):
        queries = [session_row(view, f"{entries[i]:x} 1024") for i, _ in cases
                   for view in ("explain", "explain detail=full", "asm func:", "explain")]
        rows = iter(run(exe, path, queries, decl, mode=mode))
        for i, mask in cases:
            a, b, asm, again = (next(rows) for _ in range(4))
            assert a == again and "amount" not in text(asm) and "item" not in text(asm)
            for answer in (a, b):
                for bit, name in enumerate(("amount", "item")):
                    copies = bodies[i].count(reads) if mask & (1 << bit) else 0
                    assert text(answer).count(name) == copies, (i, name, mask, answer)

    # The SysV seventh integer slot starts at entry RSP+8.
    target = path.with_suffix(".so")
    decl = "invoice u32 settle(u32 a,u32 b,u32 c,u32 d,u32 e,u32 f,u32 amount,Order* item)\n"
    for byte in (19, 20):
        body = B("4883ec08 85ff7402 31c0 c64424")+bytes([byte])+B("01 8b442410 488b542418 4883c408 c3")
        data = elf_image()
        data[0x200:0x200+len(body)] = body
        for offset in (0x428, 0x528):
            struct.pack_into("<Q", data, offset, len(body))
        target.write_bytes(data)
        for row in run(exe, target, ["explain invoice", "explain detail=full invoice"], decl):
            assert ("amount" in text(row)) == (byte == 20) and "item" in text(row), row


def joined_error(exe, path):
    # Taking the address of input five also asks for a frame audit. At the
    # join its normal predecessor must have written every reloaded byte.
    def case(module="ucrtbase.dll", symbol="abort", store=B("89442430"), branch=B("74"),
             bypass=b"", unwind="01040100 04420000"):
        head = B("4883ec28 8b442450 0301 03c2 4401c0 4401c8 488d542450 8b12 85d2")+bypass
        head += branch+bytes([len(store)+2])+store+B("eb05")
        tail = B("8b442430 4883c428 c3")
        thunk = 0x1000+((len(head)+5+len(tail)+15) & -16)
        target = head+direct(0xe8, 0x1000+len(head), thunk)+tail
        jump = B("ff25")+struct.pack("<i", 0x2160-thunk-6)
        parts = [target, jump]
        cmds = []
        for setup in (GROUP, GROUP+B("90")):
            start = 0x1000+sum((len(p)+15) & -16 for p in parts)
            pc = start+4+len(setup)
            parts.append(B("4883ec48")+setup+direct(0xe8, pc, 0x1000)+B("4883c448 c3"))
            cmds += [f"explain call:rva:{pc:x} 1", f"explain {start:x} 128"]
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[2])
        append_unwind(data, [unwind, "01000000"]+["01040100 04820000"]*2)
        add_crt_import(data, module, symbol)
        path.write_bytes(data)
        rows = [text(item) for item in run(exe, path, cmds+cmds[::-1], mode="--session")]
        assert rows[:4] == rows[4:][::-1], rows
        return rows[:4]

    for rows in (case(), case(branch=B("75")), case(store=B("90 89442430"))):
        for row in rows:
            assert "sub_1000(" in row and "mem32[rsp+32]=7" in row, row

    # An unresolved import, an exception boundary or a live bypass of
    # the home store must leave the call open, even with identical peers.
    for rows in (case(symbol="strlen"), case(module="other.dll"), case(symbol="_assert"),
                 case(store=B("89442434")), case(store=B("6689442430")), case(bypass=B("780d")),
                 case(unwind="09040100 04420000 60100000")):
        for row in rows:
            assert "sub_1000(" not in row, row


def sparse_stack(exe, path):
    # R8 is absent between consumed registers. The first stack input
    # is read before a later call and an unclassified indexed access.
    # It is still a physical input. No argument count is known.
    regs = B("4889d9 4889f2 4989f9")
    reads = B("8b442470 4801c8 4801d0 4c01c8")
    group = FIFTH+regs

    def case(setup=group, before=b"", read=reads, late=B("488b54c440"), after=b""):
        head = B("4883ec48")+before+read+B("4885c0")
        tail = late+B("4883c448 c3")
        dest = 0x1000+((len(head)+5+len(tail)+15) & -16)
        body = head+direct(0xe8, 0x1000+len(head), dest)+tail
        row = view(exe, path, body, [group, setup if after else setup+B("90")],
                   after=after, children=[B("31c0 c3")],
                   target_unwind="01040100 04820000")[-1]
        assert "sub_1000(" not in row, row
        return row

    for row in (case(), case(late=B("83e001 488b54c430")),
                case(FIFTH+fork(B("90"), B("90"))+regs), case(fork(FIFTH, FIFTH)+regs)):
        assert "[in rcx=rbx,rdx=rsi,r9=rdi,mem32[rsp+32]=7" in row and "r8" not in row, row

    # A sparse register read can add evidence without replacing the
    # copy of the return value. Leave R8 absent in both projections.
    for setup in ("4989f9 4889d9", "4c8d4c2430 4889f9"):
        placed = B("488b5618")+FIFTH+B(setup)
        for after, dst in (("4989c6", "r14"), ("4889c3", "rbx")):
            row = case(placed, after=B(after))
            assert row.startswith(dst+"=call(") and ").rax /* in rdx */" in row, row
            assert "r8" not in row and "mem32[rsp+32]=7" in row and len(row) <= 80, row
    # Missing stores, overwritten bytes, conflicting banks and late
    # data unrelated to the original slot cannot witness this group.
    for row in (case(fork(FIFTH)+regs), case(FIFTH+fork(B("88442423"))+regs),
                case(FIFTH+fork(B("48895c241c"))+regs), case(group+SIXTH),
                case(group+B("66480f6ed3")), case(before=B("88442472")),
                case(before=B("48895c246c")), case(before=B("488906")), case(before=B("488b44c440")),
                case(before=B("48894c2450")), case(read=B("8b442470 4889c8 4801d0 4c01c8")),
                case(read=B("488b442470 4801c8 4801d0 4c01c8"))):
        assert "mem32[rsp+32]" not in row.partition("[in ")[2].split("] [prior")[0], row


def first_transfers(exe, path):
    def invoke(code, ip, end):
        target = ip+((len(code)+5+len(end)+15) & -16)
        return code+direct(0xe8, ip+len(code), target)+end, target

    # The first register goes through two direct helpers. The upper
    # helper forwards it on only one arm. The next one exposes other
    # home slots. Both callers keep RCX and RDX intact, and the
    # second reads R9D into a temporary before the call.
    one = FIFTH+B("4c8d442430 41b901000000")
    two = FIFTH+B("4c8d442438 41b902000000 44894c243c")
    homes = B("4c89442450 4c894c2458 4c8d4c2450 4c894c2428")
    load = B("488b4110 c3")

    def case(middle=homes, last=load, upper=B("498b00 4885c0 7407"), peer=two, add=b"", first=one):
        root, pc = invoke(B("56 53 4883ec28 4c89c6 4989d0 488d542420 4489cb"), 0x1000,
                          B("8b06 01d8 03442460 85c0 4883c428 5b 5e c3"))
        test, pc = invoke(B("4883ec28")+upper, pc, B("31c0 4883c428 c3"))
        home, _ = invoke(B("4883ec38")+middle, pc, B("4883c438 c3"))
        setups = [B("90"), first+add, peer]
        parts = [root, test, home, last]
        for setup in setups:
            pc = 0x1000+sum((len(p)+15) & -16 for p in parts)+4+len(setup)
            parts.append(B("4883ec48")+setup+direct(0xe8, pc, 0x1000)+B("4883c448 c3"))
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[4])
        append_unwind(data, ["01060300 0642 0230 0160 0000", "01040100 04420000",
                             "01040100 04620000", "01000000"] + ["01040100 04820000"]*3)
        path.write_bytes(data)
        cmds = []
        for addr, setup in zip(entries[5:], setups[1:]):
            cmds += [f"explain call:rva:{addr+4+len(setup):x} 1", f"explain {addr:x} 128"]
        rows = [text(item) for item in run(exe, path, cmds+cmds[::-1], mode="--session")]
        assert rows[:4] == rows[4:][::-1], rows
        return rows[:4]


    for rows in (case(), case(middle=b""), case(upper=B("498b00")),
                 case(middle=homes+B("48895c2458")), case(middle=homes+B("85d2 7401 90"))):
        for row in rows:
            assert "sub_1000(" in row, row
        for row, arg in zip(rows[::2], ("rsp+48,1", "rsp+56,2")):
            assert f"sub_1000(entry.rcx,entry.rdx,{arg},mem32[rsp+32]=7)" in row, row

    # Reject unknown calls or one-arm replacements, false endpoints,
    # stack writes crossing the frame, return slot or home area, and
    # missing or conflicting preparations in either owner.
    for rows in (case(middle=homes+B("ffd0")), case(middle=homes+B("480f44ca")),
                 case(middle=homes+B("85d2 7403 4889d1")), case(middle=homes+B("488918")),
                 case(last=B("4889c8 c3")), case(last=B("8a01 c3")), case(last=B("31c0 c3")),
                 case(last=B("65488b4110 c3")), case(last=B("488b4110 488909 c3")),
                 case(middle=homes+B("66895c24ff")), case(middle=homes+B("66895c2437")),
                 case(middle=homes+B("66895c245f")), case(add=B("b107")), case(add=B("41b102")),
                 case(add=B("c644242300")), case(peer=two+SIXTH), case(peer=B("90"))):
        for row in rows:
            assert "sub_1000(" not in row, row


    # A separate caller can tail out on one branch. On the other,
    # RDX survives from entry and RCX has an explicit new value.
    # There is no matching peer to vote for a missing consumer.
    def solo(branch="75", **options):
        arm = B("85ff "+branch+"06 4883c448 ffe0")
        setup = FIFTH+B("4189f9 4c8d442430 4889f1 4183e101")
        return case(first=B("90"), peer=arm+setup, **options)[2:]

    for rows in (solo(), solo("74"), solo(middle=homes+B("85d2 7401 90"))):
        assert "sub_1000(rsi,rdx,rsp+48,r9d,mem32[rsp+32]=7)" in rows[0], rows
        assert "sub_1000(rcx,rdx,r8,r9d,u32(7))" in rows[1], rows
    # Preserve the ordinary, fully closed consumer even if no pointer
    # load would be available under the more restrictive home rule.
    for row in solo(middle=b"", last=B("4889c8 4801c0 c3")):
        assert "sub_1000(" in row, row
    for change in (homes[10:], B("4489442450")+homes[5:], fork(homes[:5])+homes[5:],
                   homes+B("85d2 7403 4889d1"), homes+B("480f44ca"), homes+B("ffd0"),
                   homes+B("66895c245f"), homes+B("66895c2437")):
        for row in solo(middle=change):
            assert "sub_1000(" not in row, row
    for last in ("4889c8 c3", "65488b4110 c3", "488b4110 488909 c3", "89c9 8b01 c3"):
        for row in solo(last=B(last)):
            assert "sub_1000(" not in row, row


def relay_inputs(exe, path):
    # The fifth slot is read before a local address escapes. The
    # second register survives in a nonvolatile temporary until a
    # second call reads only part of it. Both owners submit fresh
    # stack groups but the first (PE entry) cannot witness a peer.
    reads = B("8b442460 0301 4401c0 410301")
    consumer = B("f7c200ffffff 0f95c0 c3")
    group = "[in rcx,rdx,r8d,r9,mem32[rsp+32]=7]"

    def case(aux=B("31c0 c3"), *, inner=None, tail=False, use=consumer,
             load=reads, save=B("4989d6"), relay=B("4c89f2"), peer=FIFTH):
        body = B("4156 4883ec30")+save+load+B("488d542420")
        end = B("4883c430 415e c3")
        child = 0x1000+((len(body)+10+len(relay)+len(end)+15) & -16)
        code = []
        if inner is not None:
            addr = child+16
            aux = direct(0xe9, child, addr) if tail else (
                B("4883ec28")+direct(0xe8, child+4, addr)+B("4883c428 c3"))
            code.append(inner)
        code.insert(0, aux)
        dest = child+sum((len(p)+15) & -16 for p in code)
        body += direct(0xe8, 0x1000+len(body), child)+relay
        body += direct(0xe8, 0x1000+len(body), dest)+end
        # Read after the short helper scan. A complete positive
        # witness must not depend on a short prefix heuristic.
        code.append(B("90")*640+use)
        setups = [FIFTH, peer, FIFTH] if peer is not None else [FIFTH, FIFTH]
        row = view(exe, path, body, setups, children=code, target_unwind="01060200 0652 02e0")[-1]
        assert "sub_1000(" not in row, row
        return row

    ok, clobber = B("31c0 c3"), B("4531f6 c3")
    for row in (case(), case(peer=B("c744242008000000")), case(aux=B("31d2 c3")),
                case(inner=ok), case(inner=ok, tail=True)):
        assert group in row, row

    # Do not infer a whole copy from a narrow move, an overwritten
    # byte, a dead copy or an unverified helper. Even a push/pop
    # needs independent evidence that its saved slot stayed intact.
    for row in (case(aux=clobber), case(aux=B("664531f6 c3")), case(aux=B("85c9 7403")+clobber),
                case(aux=B("4156 4531f6 415e c3")), case(aux=B("ffe0")),
                case(inner=clobber), case(inner=clobber, tail=True),
                case(inner=B("4883ec28 ffd0 4883c428 c3")), case(save=B("4189d6")),
                case(relay=B("4c89f2 b201")), case(use=B("4989d1 31c0 c3")),
                case(load=B("8801")+reads), case(load=B("4889442460")+reads),
                case(peer=FIFTH+SIXTH), case(peer=B("48c744242007000000")), case(peer=None)):
        assert "[in " not in row and "mem32[rsp+32]=7" in row, row


def relay_operands(exe, path):
    # Recover RDX from R14 across the first helper, then from RCX
    # across a partial use. The last leaf consumes one whole copy.
    full = B("4889d0 48c1f82f 4883f803 c3")
    def case(operand=full, relay=B("4889ca"),
             partial=B("f7c200ffffff"), aux=B("31c0 c3"), peer=FIFTH):
        body = B("4156 4883ec30 4989d6 8b442460 0301 4401c0 410301 488d542420")
        end = B("4883c430 415e c3")
        helper = 0x1000+((len(body)+13+len(end)+15) & -16)
        middle = helper+((len(aux)+15) & -16)
        body += direct(0xe8, 0x1000+len(body), helper)+B("4c89f2")
        body += direct(0xe8, 0x1000+len(body), middle)+end
        # Keep the use beyond the short input trial.
        copy = B("4883ec28")+B("90")*640+B("4889d1")+partial+relay
        final = middle+((len(copy)+10+15) & -16)
        copy += direct(0xe8, middle+len(copy), final)+B("4883c428 c3")
        parts = [body, aux, copy, operand]
        commands = []
        for setup in (FIFTH, peer, FIFTH):
            start = 0x1000+sum((len(p)+15) & -16 for p in parts)
            pc = start+4+len(setup)
            parts.append(B("4883ec48")+setup+direct(0xe8, pc, 0x1000)+B("4883c448 c3"))
            commands += [f"explain call:rva:{pc:x} 1", f"explain {start:x} 128"]
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[4])
        append_unwind(data, ["01060200 0652 02e0", "01000000", "01040100 04420000",
                             "01000000"]+["01040100 04820000"]*3)
        path.write_bytes(data)
        rows = [text(item) for item in run(exe, path, commands+commands[::-1], mode="--session")]
        assert rows[:6] == rows[6:][::-1], rows
        return rows[4:6]

    for focus, body in (case(), case(B("4883fa02 0f95c0 c3")), case(partial=B("b201 85d2")),
                        case(B("c3"), partial=B("4883fa02")),
                        case(relay=B("85c9 7405 4889ca eb03 4889ca"))):
        assert "sub_1000(entry.rcx,entry.rdx,entry.r8d,entry.r9,mem32[rsp+32]=7)" in focus, focus
        assert "sub_1000(rcx,rdx,r8d,r9,u32(7))" in body, body

    # A partial read remains useful. Even a byte union of 0xff,
    # split copies and unknown endpoints must not close the call.
    for focus, body in (case(B("c3")), case(B("c3"), partial=B("84d2 48f7c200ffffff")),
                        case(B("8bc2 c1f81f c3")), case(B("4889d0 48c1f840 c3")),
                        case(B("4889d0 4883c8ff c3")), case(B("4889d0 4839c0 c3")),
                        case(B("b201")+full), case(B("4889d0 84c0 7404 48c1f82f c3")),
                        case(B("4883fa02 0f95c0 ffe0")), case(relay=B("4889ca b201")),
                        case(relay=B("4889ca 85c9 7402 b200")),
                        case(relay=B("85c9 7405 4889ca eb03 4c89c2"))):
        assert "[in rcx,rdx,r8d,r9,mem32[rsp+32]=7]" in focus, focus
        assert "sub_1000(" not in body, body
    for focus, body in (case(aux=B("4531f6 c3")), case(peer=FIFTH+SIXTH),
                        case(peer=B("48c744242007000000"))):
        assert "[in " not in focus and "sub_1000(" not in focus+body, (focus, body)


def peer_tail(exe, path):
    # RCX/RDX/R8 are all read before the split. One path can forward
    # R9 to an open call. The other returns through a restored tail
    # which copies a home address, without consuming a fourth input.
    start = B("4883ec28 4885c9 4885d2 4983f87f 760d 4c89c2")
    body = start+direct(0xe8, 0x1000+len(start), 0x1030)+B("4883c428 c3 4883c428")
    body += direct(0xe9, 0x1000+len(body), 0x1040)
    home = B("488d442408 4889442418 31c0 c3")
    peer = B("4889d9 4889f2 4c8bc7")
    for reverse in (False, True):
        def query(read="", *, peers=2, extra=b""):
            setups = [B("4889f2 4889d9")+extra]+[peer]*peers
            if reverse:
                setups.reverse()
            rows = view(exe, path, body, setups, target_unwind="01040100 04420000",
                        children=(B("ff21"), B(read)+home))
            return rows[-1 if reverse else 0]

        assert query() == "sub_1000(rbx,rdx=rsi,entry.r8)"
        assert query("4885d2 7403 4585c9") == "sub_1000(rbx,rdx=rsi,entry.r8,entry.r9d)"
        reload = "4c894c2420 4c8b542420"
        assert query(reload+" 4d85d2") == "sub_1000(rbx,rdx=rsi,entry.r8,entry.r9)"
        for row in (query(peers=1), query(extra=FIFTH), query(extra=B("41b904000000")),
                    query(reload), query("448b542420"), query("4885d2 7404 8b442428")):
            assert "sub_1000(" not in row, row


def partial_table_reads(exe, path):
    # Both caller paths write the same physical words. The callee
    # touches their neighbours before dispatch, and uses both words
    # as pointers on one case before a large loop exhausts its walk.
    p, q = B("488b442430 8b00"), B("4c8b542438 410302")
    pair = "mem64[rsp+40],mem64[rsp+48]"
    full = B("48897c2428 4889742430")
    low = B("48897c2428")
    early = B("8b442428 0301 03c2 4401c0 4401c8 03442440 85ff 7403 31c0 c3")

    def case(loads=p+q, *, extra=b"", selector=B("418d42f9"), order=(0, 1, 0, 1), bad=False, pad=1150,
             mixed=False, wild=True, mode="--session"):
        table = 0x2000+12*(3 if mixed else 2)
        code = early+B("448b542428")+extra+selector+B("83f803 7710 4c8d1d")
        code += struct.pack("<i", table-0x1004-len(code))+B("49630483 4c01d8 ffe0 c3")
        left = 0x1000+len(code)
        code += loads+B("90")*pad+B("31c9 ffca 0f85")+struct.pack("<i", -pad-10)+B("c3")
        right = 0x1000+len(code)
        code += B("90")*64+B("31c0 c3")
        parts, cmds = [code], []
        owner = 0x1000+((len(code)+15)&-16)
        for stores in ([full, low] if mixed else [full]):
            end = B("c74424380b000000")
            intro = B("4883ec48")+(B("c704dc05000000") if wild else b"")
            intro += fork(FIFTH+stores+end, B("c744242009000000 0f11742428")+end)+REGS
            site = owner+len(intro)
            parts.append(intro+direct(0xe8,site,0x1000)+B("4883c448 c3"))
            cmds += [f"explain call:rva:{site:x} 1", f"explain {owner:x} 128"]
            owner += (len(parts[-1])+15)&-16
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        slots = [(left, right)[i]-table for i in order]
        if bad:
            slots[-1] = left+2-table  # inside the first MOV
        data += struct.pack("<4i", *slots)
        size = len(parts)*12+16
        struct.pack_into("<III", data, 0x98+240+48, size, 0x2000, size)
        append_unwind(data, ["01000000"]+["01040100 04820000"]*(len(parts)-1))
        path.write_bytes(data)
        cmds.append("switches 1000 32")
        out = [text(row) for row in run(exe, path, cmds+cmds[::-1], mode=mode)]
        assert out[:len(cmds)] == out[len(cmds):][::-1], out
        if mixed:
            assert "[in mem32[rsp+32],mem32[rsp+56]=11]" in out[2] and pair not in out[3], out
        return out[0], out[1]

    for focus, body in (case(), case(q+p, selector=B("418d42fa"), order=(1, 0, 1, 0),
                                        mixed=True, mode="--session=full")):
        assert "[in mem32[rsp+32],"+pair+",mem32[rsp+56]=11]" in focus and focus in body, (focus, body)
        assert "sub_1000(" not in focus+body
    # Removing the caller's earlier uncertain write must not convert
    # the unfinished callee into a complete prototype.
    assert "sub_1000(" not in "".join(case(wild=False))
    assert "sub_1000(" in case(wild=False, pad=180)[0]
    for focus, body in (case(fork(p, q)), case(fork(q, p)), case(bad=True),
                        case(selector=B("b801000000")), case(order=(1, 1, 1, 1)),
                        case(extra=B("4183fa09 7419"), order=(1, 1, 0, 1)),
                        case(extra=fork(B("8903 448b542428"), B("41ba08000000"))),
                        case(extra=fork(B("41ba08000000"), B("8903 448b542428"))),
                        case(B("31ff 85ff 740e")+p+q), case(B("8903")+p+q),
                        case(p+B("ff13")+q), case(p+B("8903")+q), case(extra=B("8913")),
                        case(B("4c8d5c2430 41c6430101")+p+q), case(B("8b442430 8b00")+q),
                        case(p+B("4c8b542438 41ffc2 410302")), case(B("488b442430 658b00")+q)):
        assert pair not in focus+body and "sub_1000(" not in focus+body, (focus, body)


def tail_tables(exe, path):
    # The two arms can reach one physical table with distinct home
    # contents. Reuse its graph, but always replay the incoming state.
    setup = FIFTH+B("4889d9 488d542430 4c8d442438 4989f1")
    front, back = B("4883ec28"), B("4883c428")
    store, home = B("4c894c2430"), B("4c8b542430")
    def case(n=1, *, sibling=0, left=b"", right=None, load=b"", restore=back, extra=b"",
             damage=0, alias=False, terminal="", enter_pad=False, pad=640, bridge=False, eh=False):
        first = 0x1040
        child = first+(16 if bridge else 0)
        # Exercise the full entry audit beyond the short signature scan.
        end = B("90")*pad+extra+back+B("c3")
        next_tail = child+64*n+((len(end)+(7 if terminal else 0)+15)&-16)
        def jump(at, code, target=first):
            seq = code+restore
            return seq+direct(0xe9, at+len(seq), target)

        parent = front+B("4585c9 4885c9")
        hot = jump(0x1002+len(parent),left)
        parent += B("74")+bytes([len(hot)])+hot
        parent += (back+B("31c0 c3") if right is None else
                   jump(0x1000+len(parent), right, next_tail if sibling else first))
        parts = [parent.ljust(first-0x1000,B("cc"))]
        info = "01040100 04420000"
        if bridge:
            parts.append(front+back+direct(0xe9,first+8,child))
        tables = bytearray()
        pc0 = child
        lengths = [n, sibling] if sibling else [n]
        table_base = 0x2000+12*(len(parts)+len(lengths)+1)
        for size in lengths:
            codes = bytearray(B("cc")*(64*size))
            finish = end
            stop = pc0+len(codes)+len(finish)
            if terminal:
                finish += B("ff15")+struct.pack("<i",0x2160-stop-6)+B("cc")
            read = B("48890a 8b442450 0301") if alias else B("8b442450 0301 488902")
            for i in range(size):
                base = pc0+64*i
                table = table_base+len(tables)
                seq = front+load+read+B("418900 410301") if not i else B("0301")
                seq += B("83e003 4c8d1d")
                seq += struct.pack("<i",table-base-len(seq)-4)+B("49630483 4c01d8 ffe0")
                codes[64*i:64*i+len(seq)] = seq
                for at in (48,56):
                    dest = base+64
                    if terminal and i==size-1 and (at==56 or enter_pad):
                        dest = stop + (6 if at==48 else 0)
                    q = 64*i+at
                    codes[q:q+5] = direct(0xe9,base+at,dest)
                targets = (48, 56, 48, 56+damage)
                tables += struct.pack("<4i", *(base+x-table for x in targets))

            parts.append(codes+finish)
            pc0 += (len(parts[-1])+15)&-16
        owner = pc0
        pc = owner+4+len(setup)
        parts.append(B("4883ec48")+setup+direct(0xe8,pc,0x1000)+B("4883c448 c3"))
        data, entries = program(parts)
        assert entries[-len(lengths)-1:] == ([child,next_tail,owner] if sibling else [child,owner])
        struct.pack_into("<I",data,0x98+16,owner)
        data += tables
        size = len(tables)+len(parts)*12
        struct.pack_into("<III",data,0x98+240+48,size,0x2000,size)
        append_unwind(data,[info]*(len(parts)-2)+[
            "09040100 04420000 10100000" if eh else info, "01040100 04820000"])
        if terminal:
            add_crt_import(data,"ucrtbase.dll",terminal)
        path.write_bytes(data)
        cmds = [f"explain call:rva:{pc:x} 1", f"explain {owner:x} 128", f"explain {child:x} 2048"]
        rows = [text(item) for item in run(exe, path, cmds+cmds[::-1], mode="--session")]
        assert rows[:3] == rows[3:][::-1], rows[:2]
        return rows[:2]

    for focus, body in (case(), case(4), case(4, right=b""), case(4, bridge=True),
                        case(2, right=b"", sibling=2), case(1, right=b"", sibling=3),
                        case(left=store, load=home), case(4, left=store, right=store, load=home),
                        case(terminal="abort"), case(4, pad=1060)):
        assert "sub_1000(rbx,rdx=rsp+48,rsp+56,rsi,mem32[rsp+32]=7)" in focus, focus
        assert "sub_1000(" in body, body

    # No fifth table or extra transfer credit. No unopened home,
    # stale incoming slot, extra argument, or reachable trap.
    for focus, body in (case(5), case(4, right=b"", pad=1060), case(damage=1), case(eh=True),
                        case(3, right=b"", sibling=2), case(2, right=b"", sibling=3),
                        case(left=B("44894c2430"), load=home), case(left=B("64")+store, load=home),
                        case(left=store, right=b"", load=home), case(right=store, load=home),
                        case(alias=True), case(left=B("4c8d5c2450 41c70301000000")),
                        case(restore=B("4883c420")), case(extra=B("03442458")),
                        case(terminal="strlen"), case(terminal="_assert"),
                        case(terminal="abort", enter_pad=True)):
        assert "sub_1000(" not in focus+body, (focus, body)


def extended_inputs(exe, path):
    # Forward the full integer bank, copy a stack prefix unchanged,
    # then append an immediate or a field read. A possible receiver
    # update must not turn the physical group into a declaration.
    obj = B("8b442428 03442430 0301 03c2 4401c0 4401c8 894104 4889c8 c3")
    load, copy = B("488b4108"), B("8b442470 89442420")
    peer = FIFTH + SIXTH + REGS

    def check(setup=load+copy+SIXTH, target=obj, owner=peer, n=2):
        row = view(exe, path, target, [owner]*n+[setup])[-1]
        assert "sub_1000(" not in row, row
        return row

    group = "[in rcx,edx,r8d,r9d,mem"
    for append, value in (("c744242809000000", "9"), ("8b4108 89442428", "[rcx+8]")):
        row = check(load+copy+B(append))
        assert group+"32[rsp+32]=entry.slot5.u32@" in row and "mem32[rsp+40]="+value in row, row
    wide = obj.replace(B("8b442428"), B("488b442428"))
    row = check(load+B("488b442470 4889442420")+SIXTH, wide, B("48c744242007000000")+SIXTH+REGS)
    assert group+"64[rsp+32]=entry.slot5.u64@" in row and "mem32[rsp+40]=9" in row, row

    # Wrong owner count/extent, different input or additional input,
    # intervening partial updates, unknown write alias, missing read.
    for row in (check(n=1), check(owner=FIFTH+REGS), check(owner=peer+B("c744243009000000")),
                check(copy+SIXTH), check(load+copy.replace(B("2470"), B("2478"))+SIXTH),
                check(load+copy+B("8b442470 89442428")), check(load+copy+B("8b442478")+SIXTH),
                check(target=obj.replace(B("03442430"), B("90")))):
        assert group not in row, row
    for op in ("b108", "c644242001", "488910", "c744243000000000"):
        assert group not in check(load+copy+B(op)+SIXTH)


def physical_prefix(exe, path):
    # A later slot has two different writers. It may be another input.
    # Neither consumption of the prefix nor peer agreement closes it.
    def case(gap=b"", *, peers=2, target=LEAF, store=FIFTH, arms=ARMS):
        setup = fork(*arms)+store+gap+REGS
        rows = view(exe, path, target, [setup]+[store+REGS]*peers, frame=FRAME)
        assert "call +0x1000" in rows[0], rows
        return rows[0]

    for arms in (ARMS, ARMS[::-1]):
        for gap in ("90", "c644242400"):
            assert "[in mem32[rsp+32]=7]" in case(B(gap), arms=arms)
        for gap in ("488918", "418902", "41890402", "4889040c", "c644242300",
                    "0f11442418", "4c8d642421 49891c24"):
            assert "[in mem32" not in case(B(gap), arms=arms)
        assert "[in mem32" not in case(fork(B("90"), B("418902")), arms=arms)
    for n in (0, 1):
        assert "[in mem32" not in case(B("90"), peers=n)

    # Only show a live register at the call. A superseded RHS may be
    # shown historically at the writer, never as the current R12.
    target = B("488b442428 480301 03c2 4401c0 4401c8 c3")
    store = B("4c89642420")
    copy = "mem64[rsp+32]=r12"
    for gap, live in ((B("90"), True), (B("4531e4"), False)):
        row = case(gap, target=target, store=store)
        assert copy+"@+0x1040" in row, row
        body = text(run(exe, path, ["explain 1020 128"], mode="--session")[0])
        assert ("[in "+copy+"]" in body) == live, body
        if not live:
            assert "[in mem64[rsp+32]]" in body, body

    # A single memory writer still leaves a register phi, a partial
    # definition or a prior call without a unique source.
    first, second = B("41bc07000000"), B("41bc09000000")
    spill = fork(*ARMS)+store
    for source in (fork(first, second), fork(second, first), B("41b402"),
                   direct(0xe8, 0x1030+len(FRAME[0]), 0x1020)):
        row = view(exe, path, target, [source+spill+B("90")+REGS]+[store+REGS]*2,
                   frame=FRAME, children=(B("31c0c3"),))[0]
        assert "[in mem64[rsp+32]]" in row, row
    barrier = direct(0xe8, 0x1030+len(FRAME[0])+len(spill), 0x1020)
    row = view(exe, path, target, [spill+barrier+REGS]+[store+REGS]*2,
               frame=FRAME, children=(B("31c0c3"),))[0]
    assert "[in mem64[rsp+32]" not in row, row

    # A grouped assignment and the origin of its RHS are different
    # evidence even when both refer to the same physical store.
    row = case(store=B("89d7 897c2420"))
    assert "mem32[rsp+32]=edi" in row and "mem32[rsp+32]=entry.edx@+0x1032" in row, row

    # Inline assignment, single-line page and focused query agree.
    case(target=target, store=store)
    queries = ["explain call:rva:1059 1", "explain 1020 128", "explain 1020 1 9"]
    for mode in ("--session=full", "--session"):
        for result in run(exe, path, queries+queries[::-1], mode=mode):
            row = text(result)
            assert row.count("mem64[rsp+32]") == 1 and copy in row, row


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "stack-evidence.dll"
        exe = Path(sys.argv[1]).resolve()
        physical_prefix(exe, path)
        extended_inputs(exe, path)
        relay_inputs(exe, path)
        relay_operands(exe, path)
        peer_tail(exe, path)
        partial_table_reads(exe, path)
        tail_tables(exe, path)
        first_transfers(exe, path)
        sparse_stack(exe, path)
        joined_error(exe, path)
        frame_inputs(exe, path)
        joined_declarations(exe, path)
        saved_copies(exe, path)
        named_locals(exe, path)
        private_index(exe, path)
        biased_indexes(exe, path)
    print("[PASS] x86-64 stack evidence")
