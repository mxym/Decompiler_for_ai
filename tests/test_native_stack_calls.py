"""Call-time arguments in Win64 images. The PE fixtures are never executed."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import append_unwind, direct
from test_native_callsite import run, text
from test_native_query import program

B = bytes.fromhex
REGS = B("4889d9 ba04000000 41b803000000 41b902000000")
READS = B("0301 03c2 4401c0 4401c8 c3")
LEAF = B("8b442428") + READS
FIFTH = B("c744242007000000")
SIXTH = B("c744242809000000")
SEVENTH = B("c74424300b000000")
ADDR = B("4c8d5c2420")
STORE = B("41c70307000000")
VIA = ADDR + STORE
FRAME = (B("4883ec48"), "01040100 04820000", B("4883c448 c3"))
NAME = "sub_1000("


def fork(left, right=b""):
    if right:
        left += b"\xeb" + bytes([len(right)])
    return B("85ff 74") + bytes([len(left)]) + left + right


def view(exe, path, target, setups, *, frame=FRAME, after=b"", children=(), pages=False, linkage="",
         target_unwind="01000000"):
    """Distinct callers in a single session. Depth and focus must not change a proof."""
    parts = [target, *children]
    before, unwind, end = frame
    sites = []
    for setup in setups:
        start = 0x1000 + sum((len(p)+15)//16*16 for p in parts)
        prefix = before + setup
        pc = start+len(prefix)
        parts.append(prefix + direct(0xe8, pc, 0x1000) + after + end)
        sites.append(pc)
    data, entries = program(parts)
    callers = entries[1+len(children):]
    struct.pack_into("<I", data, 0x98+16, callers[0])
    append_unwind(data, [target_unwind]+["01000000"]*len(children)+[unwind]*len(callers))
    if linkage:
        # A single external function symbol at the beginning of .text.
        name = linkage.encode("ascii") + b"\0"
        struct.pack_into("<II", data, 0x8c, len(data), 1)
        data.extend(struct.pack("<IIIhHBBI", 0, 4, 0, 1, 0x20, 2, 0, 4+len(name)))
        data.extend(name)
    path.write_bytes(data)
    exact = [f"explain call:rva:{site:x} 1" for site in sites]
    whole = [f"explain {entry:x} 128" for entry in callers]
    commands = exact + whole + exact[::-1]
    results = [text(r) for r in run(exe, path, commands, mode="--session-compact")]
    n = len(sites)
    assert results[:n] == results[2*n:][::-1], results
    if not pages:
        for small, full in zip(results[:n], results[n:2*n]):
            token = "insert(" if linkage else NAME
            assert (token in small) == (token in full), (small, full)
    return results[:n]


def expect(rows, valid):
    assert len(rows) == len(valid)
    for i, (row, good) in enumerate(zip(rows, valid)):
        assert (NAME in row) == good, (i, good, row)


def addresses(exe, path):
    # RSP aliases, a biased frame, a scaled constant, and a change of
    # stack origin before the call all designate exactly the same bytes.
    groups = [
        VIA, B("4989e3 4983c320") + STORE,
        ADDR + B("4d89da 41c70207000000"),
        B("4c8d542440 41c742e007000000"),
        B("b804000000 c704c407000000"),
        ADDR + B("4883ec10") + STORE + B("4883c410"),
        VIA + B("4883e4f0"),
    ]
    rows = view(exe, path, LEAF, [setup+REGS for setup in groups])
    expect(rows, [True]*len(groups))
    for row in rows:
        assert "mem32[rsp+32]=7" in row, row

    rows = view(exe, path, LEAF, [B("c744241007000000 4883ec10")+REGS], after=B("4883c410"))
    expect(rows, [True])
    assert "mem32[rsp+32]=7" in rows[0], rows

    bad = [
        ADDR, ADDR+B("4c89db"), ADDR+B("4989db")+STORE,
        ADDR+fork(B("4989db"))+STORE, B("4c8d5c2421")+STORE,
        VIA+B("41c60301"), VIA+B("41c6430101"), VIA+SIXTH,
        VIA+B("41c7430803000000"), VIA+fork(SIXTH),
        B("4c8d5c2428")+STORE+FIFTH, FIFTH+ADDR+B("41c60301"),
        VIA+B("4883ec10"), VIA+B("4883c410 4883ec10 4883c410"),
        VIA+B("ff1500010000"), VIA+B("4889dc"), VIA+B("4883e4c0"),
        B("c704dc07000000"), VIA+B("f0410103"),
    ]
    rows = view(exe, path, LEAF, [setup+REGS for setup in bad])
    expect(rows, [False]*len(bad))

    # A sixth store can also initialize a separate object. Its address
    # must reach a real pointer position, at the beginning of the object.
    near = [
        VIA+SIXTH+B("488d4c2428"), VIA+SIXTH+B("488d4c2429"),
        VIA+SIXTH+B("488d4c2428 4889d9"),
        VIA+SIXTH+B("498d4b08"),
    ]
    rows = view(exe, path, LEAF, [setup+REGS[3:] for setup in near])
    expect(rows, [True, False, False, True])


def joins(exe, path):
    nine = B("41c70309000000")
    back = B("85ff 75f5")
    groups = [
        ADDR+fork(STORE, STORE), ADDR+fork(STORE, nine),
        ADDR+fork(STORE), ADDR+fork(STORE, B("41c60301")),
        fork(VIA, FIFTH), VIA+fork(B("41c6430101")),
        VIA+fork(B("41c6430401")), VIA+fork(B("90"))*28,
        VIA+back, VIA+nine+back, VIA+fork(B("4883c410")),
    ]
    rows = view(exe, path, LEAF, [setup+REGS for setup in groups])
    expect(rows, [True, True, False, False, True, False, True, True, True, True, False])
    assert "mem32[rsp+32]=7" in rows[0] and "mem32[rsp+32]=7" in rows[4], rows
    assert "mem32[rsp+32]" in rows[1] and "rsp+32]=" not in rows[1], rows[1]
    assert "rsp+32]=9" in rows[9], rows[9]

    # An RSP recovery via a different base can restore the outgoing
    # area. A non-affine replacement cannot.
    restore = B("4989e2 4883ec10")
    rows = view(exe, path, LEAF, [VIA+restore+op+REGS for op in
        (B("4c89d4"), B("498d22"), B("4989da 4c89d4"))])
    expect(rows, [True, True, False])

    # Both arms submit a dword. Their values may agree only in the low
    # byte. A stronger fact must not be inferred from the branch order.
    one = B("41c70301010000")
    low = B("41c70301020000")
    byte = B("0fb6442428")+READS
    arms = [fork(one, low), fork(low, one), fork(one, one)]
    rows = view(exe, path, byte, [ADDR+a+REGS for a in arms])
    expect(rows, [True]*3)
    assert rows[0] == rows[1] and "257" not in rows[0] and "513" not in rows[0], rows
    assert "mem32[rsp+32]=257" in rows[2], rows


def overlap(exe, path):
    wide = B("488b442428")+READS
    base = ADDR+B("49c70307000000")
    stores = [base, base+B("41c6430401"), base+B("41c6430301"),
              base+B("41c6430701"), base+B("41c60303")]
    for callee, valid in ((wide, [True, False, False, False, False]),
                          (LEAF, [True, True, False, True, False])):
        rows = view(exe, path, callee, [setup+REGS for setup in stores])
        expect(rows, valid)
        for result in rows[1:]:
            assert "mem64[rsp+32]=7" not in result, result

    # One copy writes two aligned positions. It may not run beyond
    # the observed group or silently replace a masked low byte.
    packed = ADDR+B("410f1123")
    twice = B("8b442428 03442430")+READS
    rows = view(exe, path, twice, [packed+REGS, packed+B("41c6430800")+REGS])
    expect(rows, [True, False])
    expect(view(exe, path, LEAF, [packed+REGS]), [False])


def local_ranges(exe, path):
    # All 32-bit producers clear the high half of an x64 index.
    # Only a non-negative index whose minimum is above the live
    # group may avoid clobbering it. Include a join and a copy.
    tail = B("4189448330")                  # [r11+rax*4+48] = eax
    sp = B("4989e3")
    idx = B("89f0")
    cases = [
        idx+sp+tail, fork(idx, B("89f8"))+sp+tail,
        idx+B("4989c2 4c89d0")+sp+tail,
        B("4889f0")+sp+tail, fork(idx)+sp+tail,
        idx+sp+B("4189448320"), idx+sp+B("418944831f"),
        idx+B("48ffc8")+sp+tail,
    ]
    rows = view(exe, path, LEAF, [VIA+c+REGS for c in cases])
    expect(rows, [True]*3+[False]*5)
    assert all("mem32[rsp+32]=7" in row for row in rows[:3]), rows
    # High-only local writes do not touch the first byte of the
    # next candidate. A low write on either arm still competes.
    high = B("4c8d54242c 41893a")
    low = B("4c8d542428 41893a")
    rows = view(exe, path, LEAF, [VIA+op+REGS for op in (high, low+high, fork(low, high))])
    expect(rows, [True, False, False])

    # String instructions may overwrite the second or later slot
    # without the first element touching it. Zero count, a disjoint
    # destination, or an explicit later resubmission are safe.
    for kind in (B("f3a5"), B("f3ab")):
        def block(at, count):
            return B("488d7c24")+bytes([at])+B("b9")+struct.pack("<I", count)+kind
        changes = [block(24, 2), block(24, 3), block(32, 0), block(32, 1),
                   block(48, 2), block(24, 3)+VIA, B("fd")+block(48, 6)+B("fc")]
        rows = view(exe, path, LEAF, [VIA+change+REGS for change in changes])
        expect(rows, [True, False, True, False, True, True, False])
        for i in (1, 3, 6):
            assert "rsp+32]=7" not in rows[i], rows


def sources(exe, path):
    # A snapshot is not a live alias of the source register. Check
    # replacement on one arm, both arms and a loop back-edge.
    known = ADDR+B("b811000000 418903")
    live = ADDR+B("418903")
    change = B("b818000000")
    configs = [known, known+change, known+fork(change), live, live+change,
               live+fork(change), live+change+B("85ff 75f7")]
    rows = view(exe, path, LEAF, [setup+REGS for setup in configs])
    expect(rows, [True]*len(configs))
    assert all("mem32[rsp+32]=17" in r for r in rows[:3]), rows
    for row in rows[4:]:
        assert "rsp+32]=24" not in row and not row.endswith(",eax)"), row

    # The integer definition engine is shared with ordinary GPR
    # queries, including scaled LEA and changing the source width.
    value = B("b8fcffffff 83c00b 418903 31c0")
    extend = B("b807010000 0fb6c0 418903 31c0")
    scaled = B("b802000000 8d444001 418903 31c0")
    rows = view(exe, path, LEAF, [ADDR+z+REGS for z in (value, extend, scaled)])
    assert all("mem32[rsp+32]=7" in r for r in rows), rows


def ordinals(exe, path):
    # Unused interior position (argument 6), followed by a real 7th
    # read. There must be an independent caller and a complete matching
    # store at this particular call. No insertion of a default qword.
    sparse = B("8b442428 03442438")+READS
    full = FIFTH+SIXTH+SEVENTH+REGS
    rows = view(exe, path, sparse, [full]*2)
    expect(rows, [True, True])
    assert all("rsp+40]=9" in r and "rsp+48]=11" in r for r in rows), rows
    expect(view(exe, path, sparse, [full]), [False])
    for gap in (b"", B("c644242809"), fork(SIXTH), SIXTH+B("8b442428")):
        trial = FIFTH+gap+SEVENTH+REGS
        rows = view(exe, path, sparse, [full, full, trial])
        assert NAME not in rows[-1], rows
    extra = full+B("c74424380f000000")
    expect(view(exe, path, sparse, [full, full, extra]), [False]*3)

    # The observed order is RCX, XMM1, R8D, R9D, then stack.
    mixed = B("f20f2cc1 03442428 0301 4401c0 4401c8 c3")
    fp = B("f20f100b")
    groups = [fp, B("f30f100b"), fork(fp), fp+B("ba04000000"),
              B("ba04000000")+fp, fp+B("66480f7eca"), fork(fp, fp)]
    setups = [VIA+REGS[:3]+source+REGS[8:] for source in groups]
    rows = view(exe, path, mixed, setups)
    expect(rows, [True, False, False, False, False, False, True])
    assert "xmm1" in rows[0] and "rsp+32]=7" in rows[0], rows
    duplicated = fp+B("ba04000000 85d2")
    expect(view(exe, path, mixed, [VIA+REGS[:3]+duplicated+REGS[8:]]), [False])
    value = B("48b8000000000000f83f 66480f6ec8 31c0")
    same = view(exe, path, mixed, [VIA+REGS[:3]+value+REGS[8:]])[0]
    assert "f64(1.5)" in same and "rsp+32]=7" in same, same


def entries(exe, path):
    # Aliases in the callee are relative to its entry stack, 8 bytes
    # farther from RSP than the corresponding store in the caller.
    start = B("4c8d5c2428")
    read = B("418b03")+READS
    for callee, valid in ((start+read, True), (start+STORE+read, False),
                          (start+B("41c60300")+read, False),
                          (start+B("41c6430400")+read, True),
                          (B("4989e3 4983c328")+read, True),
                          (B("8b442428 8901 4889c8 c3"), False)):
        rows = view(exe, path, callee, [VIA+REGS])
        expect(rows, [valid])

    # An output buffer can be in RCX or follow the receiver in RDX.
    # Keep the observed fifth position without using an ordinary
    # source-level prototype for the four register inputs.
    hidden = [(B("8b442428 01d0 4401c0 4401c8 8901 4889c8 c3"), REGS),
              (B("8b442428 0301 4401c0 4401c8 8902 4889d0 c3"), B("4889d9 4889fa")+REGS[8:])]
    for callee, regs in hidden:
        row, = view(exe, path, callee, [VIA+regs])
        assert NAME not in row and "mem32[rsp+32]=7" in row, row

    # A tail transfer can carry the entire bank, or replace bytes.
    for replaced in (b"", FIFTH.replace(b"\x20", b"\x28"), B("c644242c00")):
        prefix = B("4585c0 4585c9 74")+bytes([5+len(replaced)])+replaced
        assert len(prefix)+6 <= 32
        wrapper = prefix + direct(0xe9, 0x1000+len(prefix), 0x1020) + B("31c0 c3")
        wrapper += b"\xcc"*(32-len(wrapper))
        rows = view(exe, path, wrapper, [VIA+REGS], children=[LEAF])
        expect(rows, [len(replaced)!=len(FIFTH)])


def folded_setup(exe, path):
    # Unknown writes kill earlier values. They do not themselves
    # populate a whole bank of later outgoing slots.
    somewhere = B("c704dc05000000")
    next_store = B("4c8d5c2428")+STORE
    cases = [somewhere+VIA, VIA+somewhere, VIA+somewhere+VIA,
             SIXTH+somewhere+VIA, next_store+FIFTH]
    rows = view(exe, path, LEAF, [case+REGS for case in cases])
    expect(rows, [True, False, True, False, False])

    # An opaque continuation may consume more than the observed
    # prefix. Only an independent preparation can confirm its extent.
    tail = LEAF[:-1]+B("85c0 7402 ffe3 c3")
    with_peer = [FIFTH, somewhere+VIA, VIA+somewhere, SIXTH+somewhere+VIA]
    expect(view(exe, path, tail, [case+REGS for case in with_peer]), [True, True, False, False])
    expect(view(exe, path, tail, [somewhere+VIA+REGS]), [False])

    # XMM1 is still live in the predecessor. A complete later
    # integer preparation supersedes it only if the target consumes
    # every integer position. Check both halves of the branch.
    old = B("f20f100b")
    left, right = VIA+REGS, FIFTH+REGS
    rows = view(exe, path, LEAF, [old+fork(left, right),
                                 old+fork(left+old, right),
                                 old+fork(left, old+right)])
    expect(rows, [True, False, False])

    # The nonvolatile base is set up before the fixed allocation.
    # Unwind metadata records the push and the size, not SET_FPREG.
    frame = (B("55 488d6c24ef 4883ec60"), "010a0200 0ab2 0150", B("4883c460 5d c3"))
    spill = B("488945e1")  # RBP = new RSP+79, spill at +48
    local = B("488945d9")  # at +40, before a conditional path
    cases = [spill+VIA, VIA+spill, VIA+B("4889dd")+spill, VIA+B("4889450e")]
    rows = view(exe, path, LEAF, [case+REGS for case in cases], frame=frame)
    expect(rows, [True, True, False, False])
    # Keep the earlier spill off the live preparation path. A store
    # through an actual temporary to the same position still vetoes.
    cases = [local+B("85c0 7401 90")+FIFTH, next_store+FIFTH]
    rows = view(exe, path, LEAF, [case+REGS for case in cases], frame=frame)
    expect(rows, [True, False])


def agreement(exe, path):
    # An independent call can have a register-sized gap, a dword
    # stack hole, or a longer group than this instruction.
    target = B("8b442428 03442438")+READS
    mid = B("4c8d5c2428 41c70309000000")
    mid64 = B("4c8d5c2428 49c70309000000")
    first = VIA+SIXTH+SEVENTH+REGS
    second = FIFTH+mid+SEVENTH+REGS
    expect(view(exe, path, target, [first, second]), [True, True])
    for hole in (mid64, fork(mid), mid+B("418b03"), mid+B("41c6430101")):
        expect(view(exe, path, target, [first, FIFTH+hole+SEVENTH+REGS]), [False, False])
    extra = second+B("4c8d5c2438 41c70302000000")
    expect(view(exe, path, target, [first, second, extra]), [False]*3)

    # A declaration can constrain a missing position, provided the
    # surrounding reads establish the exact ordinal and the value
    # is independently supplied at this instruction.
    for name in ("_Z6insertPiiiiiii", "_ZN6Canvas6insertEiiiiii"):
        rows = view(exe, path, target, [first, VIA+SEVENTH+REGS, second], linkage=name)
        assert ["insert(" in v for v in rows] == [True, False, True], (name, rows)
    for name in ("_Z6insertPiiiiii", "_Z6insertPiiiiiiii",
                 "_Z6insertPiiiidii", "_ZN6Canvas6insertEiiidii"):
        row, = view(exe, path, target, [first], linkage=name)
        assert "insert(" not in row, (name, row)


def exits(exe, path):
    # A local alternative that terminates in a one-byte breakpoint
    # must not make the preceding arguments of another path disappear.
    # A resumed breakpoint immediately before the call can bypass them.
    allocate, unwind, end = FRAME
    prep = VIA+REGS
    skip = B("85ff 74")+bytes([len(prep)+5+len(end)])
    expect(view(exe, path, LEAF, [skip+prep], frame=(allocate, unwind, end+B("cc"))), [True])
    skip = B("85ff 75")+bytes([len(prep)+1])
    expect(view(exe, path, LEAF, [skip+prep+B("cc")]), [False])

    # The resume edge must contribute unknown definitions. A new
    # complete setup beyond the rejoin is independent of those values.
    for pad in (B("90"), B("6690 0f1f00")):
        head = B("85ff 75")+bytes([1+len(pad)])+B("cc")+pad
        rows = view(exe, path, LEAF, [head+prep, VIA+head+REGS])
        expect(rows, [True, False])

    # A saved and returned output pointer is still a physical input.
    # A loop or an early alias does not turn it into a normal argument.
    for prefix in ("4c8bd9", "4c8d19"):
        hidden = B(prefix+" 8b442428 01d0 4401c0 4401c8 418903 498bc3 c3")
        rows = view(exe, path, hidden, [VIA+REGS, FIFTH+REGS])
        assert all(NAME not in v and "rsp+32]=7" in v for v in rows), rows


def shared_byte_routes(exe, path):
    # Multiple jump instructions, one table and a loop back through
    # its own targets. A copy of the table bytes at each instruction
    # would make the large case exceed the normal edge-expansion budget.
    for count, change in ((6, ""), (166, ""), (9, "base"), (8, "index"), (5, "mutable"),
                          (8, "recursive"), (74, "recursive"), (6, "interior"),
                          (98, "schedule"), (10, "copy"), (10, "alias-call"),
                          (7, "partial"), (6, "implicit"), (9, "cmov"), (9, "alias-low"),
                          (6, "alias-cut"), (8, "short"), (7, "moved")):
        entry = 0x1010
        home, unwind, end = FRAME
        ordinary = change in ("", "schedule", "copy")
        recursive = change in ("recursive", "interior", "alias-call")
        if recursive:
            home, unwind, end = B("53 4883ec40"), "01050200 0572 0130", B("4883c440 5b c3")
        if change=="alias-call":
            home, unwind, end = B("41 56 53 4883ec38"), "01070300 0762 0330 02e0 0000", B("4883c438 5b 41 5e c3")
        code = bytearray(home+B("488d1d" if recursive else "488d15")+bytes(4))
        jumps = []
        destinations = []
        for i in range(count):
            if i:
                destinations.append(entry+len(code))
            if change=="recursive" and count>64:
                code += b"\x90"*130
            if i==count-1 and recursive:
                if change=="alias-call":
                    code += B("49 89 de 31 db")  # keep the table in R14
                callee = entry if change!="interior" else entry+len(home)
                code += direct(0xe8, entry+len(code), callee)
                if change=="alias-call":
                    code += B("4c 89 f3")
            if i==count-1 and change=="base":
                code += B("89ca")
            code += B("0fb606")
            if change=="schedule":
                # Intervening constants, a cursor increment and balanced
                # stack traffic do not redefine either input.
                code += B("48 ff c6 49 b8 4433221100000000 6a 07 41 59 31 c9")
            elif change in ("copy", "alias-low", "alias-cut", "short"):
                # Different lifetimes for the table and selector copies.
                code += B("49 89 d2 31 d2 41 89 c3 31 c0")
                if i==count-1:
                    code += {"alias-low": B("41 b2 01"), "alias-cut": B("45 89 d2"),
                             "short": B("66 41 89 cb")}.get(change, b"")
                code += B("4c 89 d2 44 89 d8")
            elif i==count-1:
                code += {"index": B("89c8"), "partial": B("b4 01"), "implicit": B("f7 e1"),
                         "cmov": B("0f 45 c1"), "moved": B("6a 00 58")}.get(change, b"")
            jumps.append(entry+len(code))
            code += B("ff24c3" if recursive else "ff24c2")
        last = entry+len(code)
        destinations.append(last)
        code += VIA+REGS
        call = entry+len(code)
        code += direct(0xe8, call, 0x1000)+end
        data, starts = program([LEAF, code])
        assert starts[1]==entry
        append_unwind(data, ["01000000", unwind])
        section = 0x98+240+40
        base, size, raw = struct.unpack_from("<III", data, section+12)
        va = struct.unpack_from("<Q", data, 0x98+24)[0]
        data += bytes(-size%8)
        table = base+len(data)-raw
        struct.pack_into("<i", data, 0x200+entry-0x1000+len(home)+3, table-entry-len(home)-7)
        for i in range(256):
            data += struct.pack("<Q", va+destinations[i%count])
        size = len(data)-raw
        struct.pack_into("<III", data, section+8, size, base, size)
        struct.pack_into("<I", data, 0x98+16, entry)
        if change=="mutable":
            struct.pack_into("<I", data, section+36, 0xc0000040)
        path.write_bytes(data)
        commands = [f"xref {last:x} 256", "function-asm entry 4"]
        if ordinary:
            commands += [f"explain {jumps[-1]:x}[{count-1}] 1", f"explain call:rva:{call:x} 1"]
        if recursive and change!="interior":
            commands += [f"explain {jumps[-1]:x}[*] 4", f"explain {jumps[-1]:x}[{count-1}] 1",
                         f"explain call:rva:{call:x} 1"]
        refs, listing, *views = run(exe, path, commands)
        known = {row["rva"] for row in refs["lines"] if row["text"]=="indirect-jump"}
        if recursive and change!="interior":
            assert jumps[-1] not in known and jumps[0] in known, (known, jumps)
            assert "Win64 ABI" in views[0]["scope"] and len(views[0]["lines"])==4, views
            assert "Win64 ABI" in views[1]["scope"] and views[1]["lines"][0]["rva"]==last, views
            expected = "u32(7)" if count>64 else "mem32[rsp+32]=7"
            assert NAME in text(views[2]) and expected in text(views[2]), views[2]
            continue
        if not ordinary:
            assert jumps[-1] not in known, (change, known)
            continue
        assert known==set(jumps), (count, len(known), sorted(set(jumps)-known)[:4])
        assert "unresolved indirect jump" not in listing["scope"], listing
        assert views[0]["lines"][0]["rva"]==last, views[0]
        assert NAME in text(views[1]) and "rsp+32]=7" in text(views[1]), views[1]


def alias_rows(exe, path):
    # Distinct literal selectors merge before a single relative load.
    # One path crosses a non-leaf call with the selector in ESI.
    home, unwind, end = B("56 4883ec40"), "01050200 0572 0160", B("4883c440 5e c3")
    helper = B("56 4889ce 4883ec20") + direct(0xe8, 0x1018, 0x1000) + B("4883c420 5e c3")
    entry = 0x1030
    for change in ("", "new", "interior", "indirect", "unknown", "open", "window"):
        code = bytearray(home)
        if change=="open":
            code += B("85 d2 75 02 ff e3")
        if change=="window":
            code += b"\x90"*4608
        if change=="indirect":
            indirect = len(code)
            code += B("48 8d 05")+bytes(4)+B("ff d0")
        if change=="interior":
            inside = entry+len(code)
            code += bytes(5)
        pending = []
        for i in range(5):
            if i<4:
                code += B("83 ff")+bytes([i])+B("75")+bytes([12 if i==3 else 7])
            code += B("be")+struct.pack("<I", i)
            if i==3:
                code += direct(0xe8, entry+len(code), 0x1010)
            if i<4:
                pending.append(len(code))
                code += B("eb 00")
        if change=="unknown":
            code[-5:]=B("89 ce 90 90 90")
        for pc in pending:
            code[pc+1]=len(code)-pc-2
        code += B("40 0f b6 c6 48 8d 0d")+bytes(4)
        after = entry+len(code)
        code += B("48 63 04 81 48 01 c8")
        jump = entry+len(code)
        code += B("ff e0")
        dest = entry+len(code)
        if change=="interior":
            code[inside-entry:inside-entry+5] = direct(0xe8, inside, dest)
        if change=="indirect":
            struct.pack_into("<i", code, indirect+3, dest-entry-indirect-7)
        code += VIA+REGS
        call = entry+len(code)
        code += direct(0xe8, call, 0x1000)+end
        targets = [dest]
        for i in range(4):
            targets.append(entry+len(code))
            code += B("31 c0")+end
        data, offsets = program([LEAF, helper, code])
        assert offsets[-1]==entry
        append_unwind(data, ["01000000", "01080200 0832 0160", unwind])
        section = 0x98+240+40
        base, size, raw = struct.unpack_from("<III", data, section+12)
        table = base+len(data)-raw
        struct.pack_into("<i", data, 0x200+after-4-0x1000, table-after)
        for index in (0, 1, 2, 4 if change=="new" else 0, 3):
            data += struct.pack("<i", targets[index]-table)
        size = len(data)-raw
        struct.pack_into("<III", data, section+8, size, base, size)
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        queries = [f"explain call:rva:{call:x} 1", f"explain {jump:x}[3] 2",
                   f"xref {targets[4]:x} 8", "function-asm entry 1"]
        result, row, refs, body = run(exe, path, queries, mode="--session-compact")
        good = change in ("", "window")
        answer = text(result)
        assert (NAME in answer)==good, (change, result)
        if good:
            assert ("u32(7)" if change=="window" else "rsp+32]=7") in answer, result
        assert "assuming ABI" in row["scope"], (change, row)
        assert "unresolved indirect jump" in body["scope"], (change, body)
        assert not any(edge["text"]=="indirect-jump" for edge in refs["lines"]), (change, refs)


def masked_rows(exe, path):
    # A mask covers 16 words. Only 10 of them form a pointer array.
    entry = 0x1010
    home, end = B("41 54 4883ec40"), B("4883c440 41 5c c3")
    for change in ("", "added", "split", "writable", "alias", "later"):
        code = bytearray(home+B("4c 8d 25")+bytes(4)+B("89 c8 83 e0 0f"))
        jump = entry+len(code)
        code += B("41 ff 24 c4")
        dest = entry+len(code)
        code += VIA + REGS
        call = entry+len(code)
        code += direct(0xe8, call, 0x1000)+end
        targets = [dest]
        for i in range(9):
            targets.append(entry+len(code))
            code += B("b8")+struct.pack("<I", i)+end
        data, offsets = program([LEAF, code])
        assert offsets[-1]==entry
        append_unwind(data, ["01000000", "01060200 0672 02c0"])
        section = 0x98+240+40
        base, size, raw = struct.unpack_from("<III", data, section+12)
        va = struct.unpack_from("<Q", data, 0x98+24)[0]
        data += bytes(-size%8)
        table = base+len(data)-raw
        after = entry+len(home)+7
        struct.pack_into("<i", data, 0x200+after-4-0x1000, table-after)
        fixups = [0xa000+(table%4096)+i*8 for i in range(10)]
        words = [va+x for x in targets]+[0]*6
        if change=="added":
            fixups += [fixups[0]+12*8, 0]
            words[12]=va+0x1000
        if change=="split":
            fixups += [fixups[0]+12*8+1, 0]
        if change=="alias":
            fixups += [fixups[0]+12*8]*2
        if change=="later":
            words[13]=va+dest
        data += struct.pack("<16Q", *words)
        reloc = base+len(data)-raw
        length = 8+2*len(fixups)
        data += struct.pack("<II", table&~4095, length)+struct.pack(f"<{len(fixups)}H", *fixups)
        struct.pack_into("<II", data, 0x98+152, reloc, length)
        size = len(data)-raw
        struct.pack_into("<III", data, section+8, size, base, size)
        struct.pack_into("<I", data, 0x98+16, entry)
        if change=="writable":
            struct.pack_into("<I", data, section+36, 0xc0000040)
        path.write_bytes(data)
        outside = change in ("later", "writable")
        commands = ["explain entry 64"] if outside else [
            f"explain call:rva:{call:x} 1", f"explain {jump:x}[*] 20", "function-asm entry 1"]
        result, *pages = run(exe, path, commands, mode="--session-compact")
        assert (NAME in text(result))==(change in ("", "added")), (change, result)
        if not outside:
            assert len(pages[0]["lines"])==10, (change, pages[0])
            assert "selector range unproven" in pages[1]["scope"], (change, pages[1])


def restored_tails(exe, path):
    # Prove local predecessors independently of the tail destination.
    # The short constant moves may have unrelated instructions between
    # PUSH and POP, or may straddle a merge.
    home, unwind = B("53 4883ec40"), "01050200 0572 0130"
    tail = B("4883c440 5b ff e0")
    for before, finish, expected in (
        ("6a 04 89 c9 5a", tail, True),
        ("6a 04 6a 07 59 5b", tail, True),
        ("6a 04 85c0 7402 89c9 5a", tail, True),
        ("6a 04 85c0 7401 5a", tail, False),
        ("6a 04", tail, False),
        ("6a 04 59", B("4883c438 5b ffe0"), False),
        ("6a 04 59", B("4883c440 5f ffe0"), False),
        ("6a 04 59", B("4883c440 5b ffe4"), False),
        ("6a 04 59", B("4883c440 5b ff2424"), False),
        ("6a 04 59", B("4883c440 5b ff640710"), False),
        ("6a 04 59", B("4883c440 5b ff6010"), True),
    ):
        value = view(exe, path, LEAF, [VIA+REGS], frame=(home, unwind, b""),
                     after=B(before)+finish)
        assert (NAME in value[0])==expected, (before, finish, value)


def fixed_writes(exe, path):
    # Size-optimized code often clears a slot with AND, or sets all
    # bits with OR. A non-absorbing mask still needs the old memory.
    zero = B("8364242000")
    via = ADDR+B("49832300")
    one = B("48834c2420ff")
    for target in (LEAF, B("4c8d5c2428 418b03")+READS):
        setups = [zero, via, one, ADDR+B("41830bff"), fork(via, zero),
                  B("83642420fe"), B("834c242001"), B("f08364242000"),
                  B("8064242000"), B("8364242100"), B("814c2420ff000000")]
        rows = view(exe, path, target, [op+REGS for op in setups])
        expect(rows, [True]*5+[False]*6)
        assert "mem32[rsp+32]=0" in rows[0] and "mem64[rsp+32]=0" in rows[1], rows
        assert "mem64[rsp+32]=-1" in rows[2] and "mem32[rsp+32]=-1" in rows[3], rows
        # A qword and dword store agree only on the low dword.
        assert rows[4].endswith(",u32(0))"), rows
        extra = [zero+SIXTH+REGS, FIFTH+zero.replace(B("2420"), B("2428"))+REGS]
        for args in extra:
            expect(view(exe, path, target, [args]), [False])
        # Two independent callers can corroborate the unused suffix
        # of a closed ordinary layout. Both stores are assignments.
        if target == LEAF:
            for pair in (extra, extra[::-1]):
                rows = view(exe, path, target, pair)
                expect(rows, [True, True])
                for i, args in enumerate(pair):
                    value = 9 if args == extra[0] else 0
                    assert f"mem32[rsp+40]={value})" in rows[i], rows

    # Writing a constant to the incoming slot does not consume the
    # caller's old data. A prior read on another arm is independent.
    for mask in ("8364242800", "834c2428ff", "4c8d5c2428 41832300"):
        rows = view(exe, path, B(mask)+LEAF, [VIA+REGS])
        assert "sub_1000(" not in rows[0] or "rsp+32]" not in rows[0], rows
    # A complete page and a focused page see identical push/pop pairs.
    prep = via+B("4889d9 6a04 5a 6a03 4158 6a02 4159")
    for n in (16, 8300):
        rows = view(exe, path, LEAF, [B("90")*n+prep], pages=True)
        expect(rows, [True])
        assert "rsp+32]=0" in rows[0] and ",3,2," in rows[0], rows


def consumed_lanes(exe, path):
    # The wire width is determined jointly. A compiler is allowed
    # to move a whole dword through several registers before using
    # only DL or DX. Check both direct and computed submissions.
    byte = B("c644242007")
    word = B("66c74424200700")
    setups = [byte, word, ADDR+B("41c60307"), VIA]
    load = B("8b442428")
    for prefix in (load, B("4c8d5c2428 418b03")):
        for op, width in (
                ("0fb6c0", 8), ("0fbfc0", 16),
                ("4189c2 4589d3 410fb6c3", 8),
                ("25ff000000", 8), ("25ffff0000", 16),
                ("88442408 31c0 0fb6442408", 8),
                ("6689442408 31c0 0fb7442408", 16),
                ("85c0 0fb6c0", 32), ("f6c4ff 0fb6c0", 16),
                ("4189c2 0fb6c0 4585d2", 32),
                ("4189c2 0fb6c0 418802", 32),
                ("89442408 0fb6c0", 32)):
            rows = view(exe, path, prefix+B(op)+READS, [setup+REGS for setup in setups])
            expect(rows, [width<=8, width<=16, width<=8, True])
            if width==8:
                assert "mem8[rsp+32]=7" in rows[0], rows
            if width==16:
                assert "mem16[rsp+32]=7" in rows[1], rows

    # One wide use on either branch, a live partial overwrite, or a
    # low copy followed by a full return contradicts a byte argument.
    for op, valid in ((fork(B("a8ff"), B("0fb6c0")), True),
                      (fork(B("85c0"), B("0fb6c0")), False),
                      (fork(B("0fb6c0"), B("85c0")), False),
                      (B("4189c2 41b202 4585d2"), False),
                      (B("4189c2 4531d2 4585d2"), True),
                      (B("0fb6c4"), False)):
        rows = view(exe, path, load+op+B("0fb6c0")+READS, [byte+REGS, VIA+REGS])
        expect(rows, [valid, True])

    # Two different low widths in the same bank. Swapping them
    # changes which high byte is missing.
    pair = B("448b542428 8b442430 450fb6d2 0fb7c0 4401d0")+READS
    for first, second, valid in ((byte, word, True), (word, byte, False),
                                 (byte, byte, False), (FIFTH, FIFTH, True)):
        prep = first+second.replace(B("2420"), B("2428"))+REGS
        expect(view(exe, path, pair, [prep]), [valid])

    # Old object contents are read on a path returning the receiver.
    # An alternate scalar return also rules out a uniform output.
    for tail in (B("0301 8901 4889c8 c3"), B("85c0 7401 c3 8901 4889c8 c3")):
        rows = view(exe, path, load+B("01d0 4401c0 4401c8")+tail, [VIA+REGS, FIFTH+REGS])
        expect(rows, [True, True])


def output_copies(exe, path):
    # Local aggregate materialization through a saved RCX. Each
    # variant copies precisely 24 bytes into the caller's buffer.
    # The machine input must remain visible without adding a fifth
    # source-level argument to a four-argument function.
    prologue = B("48894c2408 56 57 4883ec28")
    fill = B("8b442460 01d0 4401c0 4401c8 89442410 4889542418 4c89442420")
    loads = B("488b7c2440 488d742410")
    result = B("488b442440")
    end = B("4883c428 5f 5e c3")
    frame = "010b0300 0b42 0770 0660 0000"

    def views(size, kind, before=loads, tail=result):
        operation = B("b9")+struct.pack("<I", size)+kind
        body = prologue+fill+before+operation+tail+end
        return view(exe, path, body, [VIA+REGS, FIFTH+REGS], target_unwind=frame)

    for count, op in ((24, "f3a4"), (12, "f366a5"), (6, "f3a5"), (3, "f348a5")):
        outputs = views(count, B(op))
        assert all(NAME not in v and "rsp+32]=7" in v for v in outputs), outputs
    # An independent scalar result, a loop count of zero, or a copy
    # extending past a local allocation cannot prove the same echo.
    for count, tail in ((0, result), (24, B("b807000000"))):
        rows = views(count, B("f3a4"), tail=tail)
        expect(rows, [True, True])
        assert all("mem32[rsp+32]=7" in v for v in rows), rows
    rows = views(48, B("f3a4"))
    assert all("[in " not in v for v in rows), rows
    # A return value must never be substituted for the saved
    # address if the slot was overwritten on the way out.
    rows = views(24, B("f3a4"), tail=B("48c744244000000000")+result)
    assert all("[in " not in v for v in rows), rows

    # The copy can be the only consumer of RDX on a scalar-return
    # branch. Keeping only the write would lose the second input.
    body = B("56 57 4883ec28 8b442460 0301 4401c0 4401c8 89442410")
    body += B("4889d7 488d742410 b903000000 f348a5 31c0")+end
    regs = B("4889d9 4889fa")+REGS[8:]
    rows = view(exe, path, body, [VIA+regs, FIFTH+regs], target_unwind="01060300 0642 0270 0160 0000")
    expect(rows, [True, True])
    assert all("rbx,rdx=rdi," in v and "rsp+32]=7" in v for v in rows), rows


def vector_sources(exe, path):
    # The first copy from the argument is a full register move.
    # Only the low element is consumed by the second instruction.
    word = B("f30f100b")
    wide = B("f20f100b")
    fixtures = [VIA+REGS[:3]+src+REGS[8:] for src in (word, wide)]
    finish = B("03442428 0301 4401c0 4401c8 c3")
    for chain in ("0f28e1", "0f28e9 0f28e5", "660f6fe1", "0f10e1"):
        for consume, valid in (("f30f2cc4",[True,False]), ("f20f2cc4",[False,True])):
            body = B(chain+consume)+finish
            rows = view(exe, path, body, fixtures)
            expect(rows, valid)
    # Moving the fourth dword into lane zero cannot make the
    # original input a float. Neither can a competing packed use.
    for opaque in ("0f28e1 0fc6e4ff", "0f28e1 0f1123"):
        expect(view(exe, path, B(opaque+" f30f2cc4")+finish, fixtures), [False, False])
    # A real comparison guard can retire a scratch XMM definition.
    # Reaching the call with another competing write still fails.
    prefix = B("0f57c0 0f2ed0 7401 90")
    shadow = B("f30f1003")
    expect(view(exe, path, LEAF, [prefix+VIA+REGS, prefix+shadow+VIA+REGS]), [True, False])


def entry_allocations(exe, path):
    # PUSH RAX can encode an eight-byte allocation. Its saved bytes
    # are never incoming ABI arguments. They remain uninitialized
    # until a definite write, including in the presence of aliases.
    info = "01010100 01020000"
    start = B("50 4c8d542430 418b02")
    end = READS[:-1]+B("4883c408 c3")
    for use, valid in ((b"", True), (B("030424"), False),
                       (B("891424 030424"), True),
                       (B("891424 48030424"), False),
                       (fork(B("891424"))+B("030424"), False)):
        rows = view(exe, path, start+use+end, [VIA+REGS], target_unwind=info)
        expect(rows, [valid])
    expect(view(exe, path, start+end, [VIA+REGS]), [False])

    # A register home written on all paths is private storage even
    # if a call subsequently changes it. A read before the store
    # would make the same layout ambiguous.
    start = B("4883ec38 4c8d542460 418b02 0301 01d0 4401c0 4401c8")
    end = B("ffd3 8b442440 4883c438 c3")
    for spill, valid in ((B("89442440"), True), (b"", False), (fork(B("89442440")), False)):
        rows = view(exe, path, start+spill+end, [VIA+REGS], target_unwind="01040100 04620000")
        expect(rows, [valid])


def recursive_sources(exe, path):
    # RCX, XMM1, R8D, R9D, and a stack dword have direct consumers.
    # One branch can return without ever calling the function.
    def run_self(first, other=None, base=True):
        start = B("4883ec38 f20f2cc1 03442460 0301 4401c0 4401c8 85c0")
        stop = B("31c0 4883c438 c3")
        sites = []

        def arm(at, setup):
            call = 0x1000+at+len(setup)
            sites.append(call)
            return setup + direct(0xe8, call, 0x1000)

        if other is None:
            arms = arm(len(start)+2, first)
        else:
            left = arm(len(start)+6, first)
            right = arm(len(start)+8+len(left), other)
            arms = fork(left, right)
        test = bytes([0x74, len(arms)]) if base else B("9090")
        # Process startup is not an ordinary Win64 call.
        data, entries = program([start+test+arms+stop, B("31c0 c3")])
        struct.pack_into("<I", data, 0x98+16, entries[1])
        append_unwind(data, ["01040100 04620000", "01000000"])
        path.write_bytes(data)
        queries = [f"explain call:rva:{pc:x} 1" for pc in sites]
        rows = [text(r) for r in run(exe, path, queries+["explain 1000 48"]+queries,
                                     mode="--session-compact")]
        n = len(queries)
        assert rows[:n] == rows[n+1:], rows
        assert rows[n].count(NAME) == sum(NAME in row for row in rows[:n]), rows
        return rows[:n]

    for valid, value in ((VIA, "mem32[rsp+32]=7"), (B("89442420"), "eax"),
                         (fork(VIA, FIFTH), "mem32[rsp+32]=7")):
        rows = run_self(valid)
        expect(rows, [True])
        assert f",xmm1.f64,r8d,r9d,{value})" in rows[0], rows
    expect(run_self(VIA, FIFTH), [True, True])
    expect(run_self(VIA, base=False), [False])
    for bad in (b"", VIA+SIXTH, B("88442420"), fork(FIFTH), VIA+B("31d2")):
        expect(run_self(bad), [False])
        # One valid and one invalid back edge still cannot prove
        # the layout. Reverse their discovery order too.
        expect(run_self(VIA, bad), [False, False])
        expect(run_self(bad, VIA), [False, False])


def continuation_and_homes(exe, path):
    # An intervening call may force the caller to spill a volatile
    # register immediately above the arguments. A load into another
    # register, a different width, or a restore on only one arm
    # cannot justify throwing that store away.
    for save, load, mismatch in (("4c89542428", "4c8b542428", "4c8b5c2428"),
                                 ("f20f11642428", "f20f10642428", "f30f10642428")):
        setup = VIA+B(save)+REGS
        for after, ok in ((B(load), True), (B("90 85c0")+B(load), True),
                          (B(mismatch), False), (fork(B(load)), False), (b"", False)):
            rows = view(exe, path, LEAF, [setup], after=after)
            expect(rows, [ok])
            if ok:
                assert "rsp+32]=7" in rows[0] and "rsp+40]" not in rows[0], rows
    # Two independent preparations can corroborate a trailing
    # unused position. Do not use the same evidence twice or
    # silently convert a conflicting width.
    extra = VIA+SIXTH+REGS
    second = VIA+B("c744242805000000")+REGS
    rows = view(exe, path, LEAF, [extra, second])
    expect(rows, [True, True])
    assert "rsp+40]=9" in rows[0] and "rsp+40]=5" in rows[1], rows
    expect(view(exe, path, LEAF, [extra]), [False])
    expect(view(exe, path, LEAF, [extra, VIA+B("48c744242805000000")+REGS]), [False, False])

    # An address or later read in only one of two independent
    # callers prevents it from certifying an unused position.
    for alias in (B("488d442429"), B("488d442428 31c0"), B("4c8d542424 498b02")):
        expect(view(exe, path, LEAF, [extra, alias+second]), [False, False])
    for load in (B("8b442428"), B("488b442424"), B("4c8d542427 418b4201")):
        expect(view(exe, path, LEAF, [extra, second], after=b"\x90"*13+fork(load)), [False, False])

    # Return storage may be saved in a home slot and read through a
    # different register. An intervening write or a read of the old
    # object contradicts an unqualified output-buffer interpretation.
    save = B("48894c2408 31c9 8b442428 01d0 4401c0 4401c8")
    use = B("4c8b542408")
    tail = B("418902 4c89d0 c3")
    for mid, output in ((use, True), (use+B("410302"), False),
                        (B("48895c2408")+use, False)):
        rows = view(exe, path, save+mid+tail, [VIA+REGS, FIFTH+REGS])
        if output:
            assert all(NAME not in r and "rsp+32]=7" in r for r in rows), rows
        else:
            assert all("rsp+32]=7" in r for r in rows), rows


def joined_submissions(exe, path):
    # The earlier unplaced write is dead on both paths. Distinct
    # writers can agree on the slot width but disagree on its value.
    wild = B("c704dc05000000")
    other = B("c744242009000000")
    tail = LEAF[:-1]+B("85c0 7402 ffe3 c3")
    for left, right in ((FIFTH, other), (other, FIFTH), (FIFTH, FIFTH)):
        setup = wild+fork(left, right)+REGS
        rows = view(exe, path, tail, [setup, FIFTH+REGS])
        expect(rows, [True, True])
        assert "mem32[rsp+32]" in rows[0], rows
        assert ("rsp+32]=7" in rows[0]) == (left == right), rows
        assert "rsp+32]=9" not in rows[0], rows

    for bad in (b"", VIA, B("c644242009"), other+wild,
                other+B("c644242101"), other+B("ff1500010000")):
        setup = wild+fork(FIFTH, bad)+REGS
        rows = view(exe, path, tail, [setup, FIFTH+REGS])
        assert NAME not in rows[0], rows

    # The only caller cannot close an opaque tail. Even a freshly
    # written #6 has no independent consumer here.
    sparse = LEAF[:4]+B("03442438")+tail[4:]
    for extra in (b"", SIXTH):
        setup = wild+fork(FIFTH+extra+SEVENTH, other+extra+SEVENTH)+REGS
        row, = view(exe, path, sparse, [setup])
        assert NAME not in row and "mem32[rsp+32]" in row and "rsp+48]=11" in row, row
        assert "rsp+32]=" not in row and "rsp+40]" not in row, row


def selected_inputs(exe, path):
    # The two data operands of CMOV must be independently prepared.
    # A self move can truncate a prior value, never create one.
    target = B("8b442428 0301 4801d0 4c01c0 4c01c8 85c0 7402 ffe3 c3")
    prefix = B("c704dc05000000")+fork(FIFTH, B("c744242005000000"))
    prefix += B("4889d9 4889fa 4989e9")
    cases = (
        ("41b803000000 41ba05000000", True),
        ("4c8b03 4589c0 41ba05000000", True),
        ("4c8b03 49c7c205000000 66490f7ec3 4d01da", True),
        ("4c8b03 49c7c205000000", True),
        ("4589c0 41ba05000000", False),
        ("4c8b03 4589c0 41b203", False),
        ("4c8b03 4c8d542430", False),
        ("4c8b03 4c8d542430 4901da", False),
        ("4c8b03", False),
    )
    groups = [prefix+B(code+" 85c0 4d0f45c2") for code, _ in cases]
    rows = view(exe, path, target, groups+[FIFTH+REGS])
    expect(rows, [good for _, good in cases]+[True])
    for row, (_, good) in zip(rows, cases):
        if good:
            assert ",r8," in row and "rsp+32]=" not in row, row


def prefix_with_spill(exe, path):
    target = LEAF[:-1]+B("85c0 7402 ffe3 c3")
    save = B("4889442428 31c0")
    other = B("c744242009000000")
    for pair in ((FIFTH, FIFTH), (FIFTH, other), (other, FIFTH)):
        setup = save+fork(*pair)+REGS
        row, = view(exe, path, target, [setup])
        assert NAME not in row and "[in mem32[rsp+32]" in row, row
        assert ("rsp+32]=7" in row) == (pair[0] == pair[1]), row
        assert "rsp+40]" not in row and "rsp+32]=9" not in row, row

    for change in (fork(FIFTH), fork(FIFTH, VIA), fork(FIFTH, other)+B("c644242101"),
                   fork(FIFTH, other)+B("c704dc05000000")):
        row, = view(exe, path, target, [save+change+REGS])
        assert NAME not in row and "[in mem32" not in row, row

    for store in (SIXTH, B("4c89542428"), B("48c744242809000000")):
        row, = view(exe, path, target, [store+fork(FIFTH, other)+REGS])
        assert NAME not in row and "[in mem32" not in row, row

    # A physical group can be longer than the compact expression
    # limit. Keep the actual return-register copy in the same row.
    target = LEAF[:4]+B("448b542430 4401d0 448b542438 4401d0")+target[4:]
    args = FIFTH+SIXTH+SEVENTH
    setup = B("4889442438 31c0")+fork(args, args)+REGS
    for post, result in (("4889c6", "rsi=call(+0x1000"), ("89c6", "esi=call(+0x1000")):
        row, = view(exe, path, target, [setup], after=B(post))
        assert result in row and "mem32[rsp+48]=11" in row, row
        assert (".rax" if post == "4889c6" else ".eax") in row, row
    row, = view(exe, path, target, [setup], after=B("31c0 4889c6"))
    assert "rsi=call(" not in row and "mem32[rsp+48]=11" in row, row


def local_object_boundary(exe, path):
    # A write at the start of a local object looks like another
    # argument. An independent target and two other owners must
    # confirm the observed input range.
    store = B("4889442428")
    link = B("488d442428 4889442438")
    unknown = B("4c8b1f 41804b0b01")
    regs = B("4889f9")+REGS[3:]
    def check(prefix, post=b"", *, peers=2, gap=b"", target=LEAF, competing=False):
        callers = [prefix+FIFTH+gap+regs]+[FIFTH+REGS]*peers
        if competing:
            callers.append(FIFTH+SIXTH+REGS)
        return view(exe, path, target, callers, after=post)[0]

    good = store+link+unknown
    for known in (good, store+fork(link, link)+unknown):
        assert "mem32[rsp+32]=7)" in check(known)
    for bad in (store+unknown, store+fork(link)+unknown, store+link+unknown+SIXTH,
                store+link+SIXTH+unknown, store+link+B("c644242b00")+unknown,
                store+B("488d442428 4889442428")+unknown, store+link+B("c704dc05000000")):
        row = check(bad)
        assert NAME not in row, row
    assert NAME not in check(good, gap=unknown)
    assert NAME not in check(good, competing=True)
    for peers in (0, 1):
        assert NAME not in check(good, peers=peers)

    # A returned element is stored through the live base of a local
    # array. Never exclude a fixed competing assignment or a volatile
    # post-call address. The contents of the array remain unknown.
    base = B("488d5c2428 31f6 48890cf3 89fe 48890cf3")
    store_result = B("488904f3")
    assert "mem32[rsp+32]=7)" in check(base, store_result)
    for post in (b"", B("488904f7"), B("488904cb"), B("488914f3")):
        assert NAME not in check(base, post)
    assert NAME not in check(SIXTH+base, store_result)
    assert NAME not in check(base, store_result, peers=1)
    assert NAME not in check(base, store_result, competing=True)


def full_store_width(exe, path):
    # A qword was passed in a stack slot. The original register
    # was reused and the receiver tests only the low dword.
    # A complete function and a focused query must still agree.
    for store, width in (("498903", 64), ("418903", 32)):
        setup = ADDR+B("488b03 "+store+" 31c0")+REGS
        rows = view(exe, path, LEAF, [setup])
        expect(rows, [True])
        whole, = run(exe, path, ["explain entry 48"], mode="--session-compact")
        assert f"mem{width}[rsp+32]" in text(whole), (rows, whole)
        assert "mem32[rsp+32]" not in text(whole) or width==32, whole


def dynamic_frames(exe, path):
    # The saved frame does not contain a fixed argument area. RAX
    # ranges over multiples of sixteen returned by a checked page
    # probe. Only the reservation after the probe may hold the dword.
    probe = B("5150 483d00100000 488d4c2418 7219 4881e900100000 "
              "48830900 482d00100000 483d00100000 77e7 4829c1 48830900 5859c3")
    for head, info, tail in (("55 4889e5", "01040205 0403 0150", "5dc3"),
                             ("555350 4889e5", "01060405 0603 0302 0230 0150", "585b5dc3")):
        frame = (B(head), info, B("4883c430 4889ec "+tail))
        anchor = 0x1000 + (len(LEAF)+15)//16*16
        start = anchor + (len(probe)+15)//16*16 + len(B(head))

        def setup(size="4883e0f0", prefix=b"", allocation=0x30, writer=VIA):
            before = prefix+B(size)
            call = direct(0xe8, start+len(before), anchor)
            area = B("4829c4 4883ec")+bytes([allocation])
            return before+call+area+writer+REGS

        for group in (setup(), setup("b880000000"), setup(writer=fork(VIA, FIFTH))):
            rows = view(exe, path, LEAF, [group], frame=frame, children=[probe])
            expect(rows, [True])
            assert "rsp+32]=7" in rows[0], rows
        for group in (setup("4883e0f8"), setup(allocation=0x20), setup(prefix=B("85ff7404")),
                      setup(prefix=B("85ff7409")), setup(writer=fork(VIA)),
                      setup(prefix=VIA, writer=b"")):
            expect(view(exe, path, LEAF, [group], frame=frame, children=[probe]), [False])
        for broken in (probe[:-3]+B("5958c3"), probe.replace(B("77e7"), B("77e8"))):
            expect(view(exe, path, LEAF, [setup()], frame=frame, children=[broken]), [False])
        invalid = (frame[0], info.replace("0150", "0170"), frame[2])
        expect(view(exe, path, LEAF, [setup()], frame=invalid, children=[probe]), [False])


def frame_variants(exe, path):
    # Establish RBP before further pushes, or with an explicit
    # bias after a sign-extended allocation. Both variants also
    # occur in functions too large for a single rendering window.
    for frame, store in (
        ((B("55 4889e5 53 4883ec48"), "01090405 0982 0530 0403 0150",
          B("4883c448 5b 5d c3")), B("4c8d5dd0")+STORE),
        ((B("55 4883c480 488dac2480000000"), "010d0385 0d03 05f2 0150 0000",
          B("4881c480000000 5d c3")), B("4c8d5da0")+STORE)):
        for n in (0, 9100):
            gap = b"\x90"*n
            rows = view(exe, path, LEAF, [s+gap+REGS for s in (store, fork(store))],
                        frame=frame, pages=bool(n))
            expect(rows, [True, False])
            assert "rsp+32]=7" in rows[0], rows
        bad = frame[0], frame[1].replace("0982", "0972").replace("05f2", "05e2"), frame[2]
        expect(view(exe, path, LEAF, [store+REGS], frame=bad), [False])


def wide_and_windowed(exe, path):
    # Span both halves of the stack bitmap and the signed disp8 boundary.
    for n in (8, 9, 13, 16):
        leaf = B("31c0")
        setup = ADDR
        for i in range(n):
            leaf += B("038424")+struct.pack("<i", 40+8*i)
            setup += B("41c783")+struct.pack("<ii", 8*i, 10+i)
        leaf += READS
        frame = (B("4881eca8000000"), "01070200 07011500", B("4881c4a8000000 c3"))
        rows = view(exe, path, leaf, [setup+REGS, setup[:-11]+REGS], frame=frame)
        expect(rows, [True, False])
        assert f"rsp+{32+8*(n-1)}]={9+n}" in rows[0], rows

    # The first store lies on a different page from the call. A side
    # entry can skip it. Focused lookup must include all predecessors.
    for n in (4089, 4100, 8300, 18500):
        gap = b"\x90"*n
        clean = VIA+fork(b"\x90")+gap+REGS
        bypass = fork(VIA)+gap+REGS
        rows = view(exe, path, LEAF, [clean, bypass], pages=True)
        expect(rows, [True, False])
        assert "rsp+32]=7" in rows[0], rows


def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        for test in (addresses, joins, overlap, local_ranges, sources, ordinals, entries, folded_setup,
                     joined_submissions, selected_inputs, prefix_with_spill, local_object_boundary, agreement, exits,
                     fixed_writes, consumed_lanes,
                     vector_sources, output_copies,
                     entry_allocations, recursive_sources, shared_byte_routes, alias_rows, masked_rows,
                     restored_tails, continuation_and_homes,
                     full_store_width, frame_variants, dynamic_frames, wide_and_windowed):
            test(exe, Path(tmp)/(test.__name__+".exe"))


if __name__ == "__main__":
    main(sys.argv[1])
