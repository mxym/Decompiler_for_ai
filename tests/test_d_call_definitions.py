"""Caller definitions and witnessed reads on Win64 continuation edges."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import append_unwind, direct, pe_call, program, run, text
from test_native_stack_calls import B, fork, view


def carried_uses(exe, path):
    def observed(after, extra=""):
        view = pe_call(exe, path, [bytes.fromhex("89c8 c3")],
                       "4189c1 " + extra + " b907000000", slots=(0x1000, 0x1010), after=after)
        return "sub_1000(7)" in view

    # The cold arm is physically before the test. Only the taken
    # edge consumes R9D. A definition before that edge kills the use.
    assert observed("eb05 4429c8 eb04 85ff 75f7")
    assert not observed("eb05 4429c8 eb07 4531c9 85ff 75f4")
    assert observed("eb05 4429c8 eb06 85ff 75f7 ebfa")

    # Propagate consumption, never mere reachability, through a join.
    assert observed("85c0 7403 4531c9 4429c8")
    assert not observed("85c0 7405 4531c9 eb03 4531c9 4429c8")
    assert observed("85c0 7402 ffd3 4429c8")
    assert not observed("85c0 7402 ffd3 90")

    # A witness in the first block must not terminate collection for
    # later GPR or low vector lanes. An opaque call proves no use.
    suffix = "4429c8 85c0 7401 90 "
    for extra, use in (("4989d0", "4c2903"), ("660fefd2", "0f1113")):
        assert observed(suffix + use, extra)
        assert not observed(suffix + "ffd3", extra)


def repeated_scalars(exe, path):
    # Direct reads after this call and a cold continuation before it
    # are independent witnesses, even when there is a backward jump.
    def spare(prefix, after):
        return "sub_1000(7)" in pe_call(exe, path, [B("89c8 c3")], prefix + " f30f101f b907000000",
                                        slots=(0x1000, 0x1010), after=after)

    assert spare("", "0f2ec3 75f1")
    assert spare("eb05 0f2ec3 eb12", "85c0 75e9")
    assert not spare("eb05 0f2ec3 eb12", "85c0 7500")

    # The helper returns a single. Only matching scalar loads on
    # *both* paths justify the continuation across another invocation,
    # irrespective of where the compiler placed the update block.
    target = B("4401c2 8b01 01d0 0f57c0 f30f2ac0 c3")
    single, double = B("f30f101f"), B("f20f101f")
    setters, compare = B("4589c8 89da 4889f1"), B("0f2ec3")
    for left in (single, double):
        for right in (single, double):
            init = B("f30f105704") + fork(left, right) + B("4531c9")
            for early in (False, True):
                # The two exit tests skip the rest of this iteration.
                skip = len(setters) + 5 + len(compare) + 2 if early else 2
                count = B("4183c101 4539d1 74") + bytes([skip])
                update = B("f30f58d0 0f2fd6 77") + bytes([len(count) + skip]) + count
                if early:
                    setup = init + bytes([0xeb, len(update)]) + update + setters
                    after = compare + bytes([0x75, 256 - len(update) - skip])
                else:
                    setup = init + setters
                    after = compare + bytes([0x74, len(update) + 2]) + update
                    after += bytes([0xeb, 256 - len(after) - 7 - len(setters)])
                row, = view(exe, path, target, [setup], after=after)
                assert ("sub_1000(" in row) == (left == right == single), (early, left, right, row)

    # The live-through path stores XMM0. The other path reloads it
    # from the return value. A store witnesses only the common width.
    def spill(left, right, width, clobber=""):
        helper = B(clobber + " 488b01 4801d0 4c01c0 c3")
        setup = fork(B(left), B(right)) + B("41b80b000000 ba05000000 4889d9")
        post = B(f"4885c0 7404 {width}0f1000 {width}0f114308 85f6 75")
        post += bytes([256 - len(setup) - 5 - len(post) - 1])
        pe_call(exe, path, [helper], setup.hex(), slots=(0x1000, 0x1010), after=post.hex())
        focus = f"explain call:rva:{0x1014+len(setup):x} 1"
        states = ["sub_1000(" in text(row) for row in run(exe, path, [focus, "explain entry 128"])]
        assert states[0] == states[1]
        return states[0]

    for width, other in (("f2", "f3"), ("f3", "f2")):
        left, right = width + "0f1003", width + "0f1007"
        assert spill(left, right, width)
        assert not spill(left, right, other)
        assert not spill(left, right, width, "0f57c0")
        assert not spill(other + "0f1003", right, width)
        assert not spill(left, other + "0f1007", width)
        assert not spill(left, "0f28c1", width)
        assert not spill(left, "90", width)


def copied_bytes(exe, path):
    # The declaration consumes all bytes of ECX. The first visible read
    # uses CH, so neither a bare use nor one prepared byte is enough.
    def supplied(setup):
        view = pe_call(exe, path, [bytes.fromhex("0fb6c5 c3")], setup,
                       ("?subtotal@@YAII@Z",), (0x1080, 0x1000))
        return "subtotal(" in view

    assert supplied("89d0 88c4 89c1")
    assert not supplied("66b80100 88c4 89c1")
    assert supplied("0fb6cd")
    assert not supplied("0fbec9")
    assert not supplied("c1e120")  # SHL by a masked zero count
    assert not supplied("89d1 0fbccf")  # BSF has no defined result on zero
    assert supplied("89d0 85ff 7402 89c8 89c1")
    assert not supplied("89d0 85ff 7402 89f0 89c1")
    assert not supplied("89d0 85ff 7403 0f45c6 89c1")

    # A loop-carried copy has a reaching value on the first iteration.
    # A pure cycle, an unrelated source, or a hidden update of RCX fails.
    assert supplied("89d0 89c1 89c8 ffcf 75f8")
    assert supplied("89d0 89c1 6689c8 ffcf 75f7")
    assert not supplied("89c1 89c8 ffcf 75f8")
    assert not supplied("89d0 89c1 89f0 ffcf 75f8")
    assert not supplied("89d0 89c1 e2fc")


def competing_writes(exe, path):
    # A member's optional receiver can shift the first input. Place its
    # competing setter behind a branch in either rendering window.
    def accepted(extra, pad, stack=False):
        name = b"_ZN5Meter4readEiiii" if stack else b"_ZN5Meter4readEPi"
        callee = bytes.fromhex("8d0411 4401c0 4401c8 c3" if stack else "31d2 8b01 c3")
        caller = bytearray.fromhex("4883ec38 " + "90 " * 13 + extra + " 85db")
        caller += b"\x0f\x85" + struct.pack("<i", pad) + b"\x90" * pad
        caller += bytes.fromhex("488b4b08 89430c")
        pc = 0x1020 + len(caller)
        caller += direct(0xe8, pc, 0x1010) + bytes.fromhex("4883c438 c3")
        data, starts = program([b"\xc3", callee, caller, b"\xc3"])
        assert starts[:3] == [0x1000, 0x1010, 0x1020]
        struct.pack_into("<I", data, 0x98 + 16, starts[2])
        struct.pack_into("<II", data, 0x8c, len(data), 1)
        data += struct.pack("<IIIhHBBI", 0, 4, 0x10, 1, 0x20, 2, 0, 5 + len(name)) + name + b"\0"
        path.write_bytes(data)
        focus = f"explain call:rva:{pc:x} 1"
        first, _, repeat = run(exe, path, [focus, "explain entry 8", focus], mode="--session-compact")
        assert text(first) == text(repeat)
        return "Meter::read(" in text(first)

    for pad in (8, 4300):
        assert accepted("85ff7403 4989f8", pad)
        assert accepted("ba37000000 ffd3", pad)
        for extra in ("85ff7402 b237", "85ff7401 99", "85ff7403 0f44d7", "c7f800000000"):
            assert not accepted(extra, pad), (pad, extra)
        assert accepted("85ff7401 90", pad, True)
        assert not accepted("85ff7404 89442420", pad, True)


def joined_windows(exe, path):
    # Every comparison can branch straight to the same setter. The
    # shorter checks of a shared suffix must not consume the budget
    # again. A competing write on any one path still vetoes the call.
    def accepted(arm=0, extra=""):
        setup = b""
        for i in range(1, 13):
            setup = bytes((0x83, 0xff, i, 0x74, len(setup))) + setup
            if i == arm:
                setup = bytes.fromhex(extra) + setup
        view = pe_call(exe, path, [bytes.fromhex("8b01 c3")], setup.hex() + " 4889d9",
                       slots=(0x1000, 0x1010))
        return "sub_1000(rbx)" in view

    assert accepted()
    for arm in (1, 6, 12):
        assert not accepted(arm, "b237")
        assert not accepted(arm, "89442420")


def cold_assignments(exe, path):
    # An open callee body can still read a register on its entry
    # path. Preserve the original LEA when a later branch overwrites
    # its base, but exclude conflicting definitions across that join.
    prep = B("498d4b03 4989fb")
    tail = B("896c2420 4889fa 4c8d442430 4989f1") + B("0f11442430 0f11442438")*2
    for arm, stable in (("90", True), ("4c8d5108", True), ("4889f9", False),
                        ("30c9", False), ("488b0a", False), ("ff10", False)):
        for target, consumed in (("8b01 0302 0f", True), ("8b02 0f", False)):
            row, _ = submissions(exe, path, B(target), prep+fork(B(arm))+tail)
            assert ("rcx=r11+3@+0x1014" in row) == (stable and consumed), (arm, target, row)
            assert "sub_1000(" not in row, (arm, row)

    # Each deferred assignment jumps to the common, lower-address
    # call. None can return to a guard. An extra R8D assignment on
    # just one of those arms is a genuinely competing preparation.
    def assign(n):
        value = struct.pack("<I", n)
        return b"\xba" + value + b"\xbf" + value

    arms, common = 8, B("4889d9")
    for extra in (-1, 0, 4, 7):
        setup = cold = b""
        join = 5 * arms + len(assign(arms))
        start = join + len(common) + 5 + 2
        for i in range(arms):
            setup += bytes([0x83, 0xff, i, 0x74, start + len(cold) - len(setup) - 5])
            if i == extra:
                cold += B("4531c0")
            cold += assign(i)
            cold += bytes([0xeb, 256 + join - start - len(cold) - 2])
        setup += assign(arms) + common
        tail = bytes([0xeb, len(cold)]) + cold
        pe_call(exe, path, [B("8b01 03c2 c3")], setup.hex(), slots=(0x1000, 0x1010), after=tail.hex())
        focus = f"explain call:rva:{0x1014+len(setup):x} 1"
        for answer in run(exe, path, ["explain entry 128", focus]):
            assert ("sub_1000(rbx,edx)" in text(answer)) == (extra < 0), (extra, answer)


def home_and_vector_saves(exe, path):
    # RBX is saved before both PUSH RSI and the 64-byte allocation.
    # The home moves from +8 to +80. The XMM6 slot stays at +32.
    def hidden(records="0a72 0660 05340a00", home="50", vector="20", spill="02", extra=""):
        head = B("48895c2408 56 4883ec40 0f29742420")
        body = B("4889cb 4889d6 0f28f1 4801f3 4889d8 " + extra)
        tail = B(f"0f287424{vector} 488b5c24{home} 4883c440 5e c3")
        data, _ = program([head + body + tail])
        append_unwind(data, [f"010f0600 0f68{spill}00 " + records])
        path.write_bytes(data)
        brief, full = run(exe, path, ["explain 1000 128", "decompile 1000 128"])
        assert "push(rsi)" in text(full)
        return "push" not in text(brief)

    assert hidden()
    assert hidden("0a340a00 0a72 0660")  # Home recorded at the end of SUB.
    assert not hidden("0a72 0660 05340900")
    assert not hidden(home="48")
    assert not hidden(vector="30")
    assert not hidden(spill="03")
    assert not hidden(extra="8844242f")


def recursive_frames(exe, path):
    # On first entry RCX has already been replaced. On the back edge
    # it may still address the private qword passed to this invocation.
    setup, send = B("53 4883ec30 488b01 89f1"), B("488d4c2420 4889442420")
    for use, after, valid in (("4889cb", B("89d1"), True), ("4889cb", B("90"), False),
                              ("488b19", B("90"), True), ("488b5908", B("90"), False),
                              ("4889cb", B("66b90100"), False),
                              ("4889cb", fork(B("89d1"), B("89f1")), True),
                              ("4889cb", fork(B("89d1"), B("90")), False),
                              ("4889cb", fork(B("90"), B("89f1")), False)):
        test = B(use + " 4885c0 74")
        start = 0x1001 + len(setup + test)
        arm = send + direct(0xe8, start + len(send), 0x1000) + after
        arm += bytes([0xeb, 256 - len(test) - len(arm) - 3])
        body = setup + test + bytes([len(arm)]) + arm + B("31c0 4883c430 5b c3")
        data, _ = program([body])
        append_unwind(data, ["01050200 0552 0130"])
        path.write_bytes(data)
        brief, full, again = run(exe, path, ["explain 1000 128", "decompile 1000 128", "explain 1000 128"])
        assert brief == again and "push(rbx)" in text(full)
        assert ("push" not in text(brief)) == valid, (use, after, brief)
        assert ("rsp=entry.rsp-56" in brief["scope"]) == valid, brief


def shared_preparation(exe, path):
    # Four independent guards reconverge before the only argument.
    # Every path must reach the reset with no competing setter.
    leaf = bytes.fromhex("4883ec28 85c9 7406 ff15 20000000 4883c428 c3")
    reset = "ff1510000000 "
    guards = ("85ff 7402 89f0 ", "85db 7402 89d8 ", "85f6 7402 89e8 ", "85ed 7402 89f8 ")
    supplied = "b907000000"

    def accepted(setup):
        return "sub_1000(7)" in pe_call(exe, path, [leaf], setup, frame=0x38)

    complete = reset + "".join(guards) + supplied
    assert accepted(complete)
    assert not accepted("".join(guards) + supplied)
    assert not accepted(complete.replace("7402", "e202", 1))
    for branch in guards:
        assert not accepted(complete.replace(branch, branch[:-5] + "b237 "))

    # Genuine coalescing is safe only if *all* outstanding inputs,
    # including stack producer widths and copies, agree on that arm.
    a, b = "ba04000000 ", "41b803000000 "
    prefix, fifth = "4889d9 41b902000000 ", "c7442420 07000000 "
    first = bytes.fromhex(prefix + a + b + fifth)
    target = bytes.fromhex("8b442428 0301 4401c8 c3")
    for left, right, valid in ((a+b, a+b, True), (a+b, a, False), (a+b, b, False),
                               (a, b, False), (b, a, False), (a+b, a+"6641b80300 ", False)):
        x, y = bytes.fromhex(left), bytes.fromhex(right)
        branch = bytes((0x85, 0xff, 0x74, len(x)+2)) + x + bytes((0xeb, len(y))) + y
        other = bytes.fromhex(prefix) + branch + bytes.fromhex("85ff 7401 90 " * 2 + fifth)
        for view in submissions(exe, path, target, first, other):
            assert ("sub_1000(" in view) == valid, (left, right, view)
            if valid:
                assert "mem32[rsp+32]=7" in view, view


def callback_cell(data, target):
    # Store a file-backed, mutable pointer after the unwind rows.
    section = 0x98+240+40
    va = struct.unpack_from("<Q", data, 0x98+24)[0]
    rva, size, raw = struct.unpack_from("<III", data, section+12)
    assert rva == 0x2000 and size <= 0x200
    data.extend(bytes(raw+0x208-len(data)))
    struct.pack_into("<Q", data, raw+0x200, va+target if target else 0)
    struct.pack_into("<III", data, section+8, 0x208, rva, 0x208)
    struct.pack_into("<I", data, section+36, 0xc0000040)


def submissions(exe, path, target, *setups, callback=None):
    arms = [bytes.fromhex("4883ec48") + setup for setup in setups]
    data, starts = program([target] + [arm + bytes.fromhex("0000000000 4883c448 c3") for arm in arms])
    struct.pack_into("<I", data, 0x98 + 16, starts[1])
    for start, arm in zip(starts[1:], arms):
        pc = start + len(arm)
        off = 0x200 + pc - 0x1000
        data[off:off+5] = direct(0xe8, pc, starts[0])
    append_unwind(data, ["01000000"] + ["01040100 04820000"] * len(arms))
    if callback is not None:
        callback_cell(data, starts[1] if callback == "other" else callback)
    path.write_bytes(data)
    focus = f"explain call:rva:{pc:x} 1"
    cold, full, repeat = run(exe, path, [focus, f"explain {starts[-1]:x} 128", focus], mode="--session-compact")
    assert text(cold) == text(repeat)
    return text(cold), text(full)


def field_assignments(exe, path):
    from test_native_object_transfers import Orders
    from test_sys_core_dataflow import session, text

    pe = Orders()
    expected = {}
    # A negative ADD and a positive SUB reserve the same physical
    # frame. Query only bytes [0x80,0x84) in the fifth incoming slot.
    for alloc in ("4883c4a8", "4883ec58"):
        for middle, valid in (("", True), ("c644247f00", True), ("668944247f", False),
                              ("c684248300000000", False), ("c684248400000000", True),
                              ("4989442420", False), ("750190", False),
                              ("90 "*22, True), ("90 "*23, False)):
            prefix = alloc + middle
            ip = pe.add(prefix + " 8b842480000000 894104 4883c458 c3", 20)
            source = f"; store *[entry_rsp+0x28] load@+{ip+len(B(prefix)):x}" if valid else ""
            expected[ip] = ["arg1+0x4 write32" + source]
    pe.write(path)
    commands = [f"fields {ip:x}" for ip in expected]
    for compact in (False, True):
        rows = session(exe, path, *commands, *reversed(commands), compact=compact)
        for (ip, want), row, warm in zip(expected.items(), rows, reversed(rows)):
            assert text(row) == want == text(warm), (hex(ip), row)


def joined_field_slots(exe, path):
    from test_native_object_transfers import Orders
    from test_sys_core_dataflow import session, text

    pe = Orders()
    fifth = pe.add("488b442428 8b4004 c3")
    identity = pe.add("488b442428 c3")
    store, child, save = B("4889542420"), B("488b4210"), B("4889442420")
    source = "arg2+0x4 read32"
    cases = {}

    def case(prefix, expected, cold=b""):
        for target, after in ((fifth, b""), (identity, B("8b4804"))):
            before, end = prefix, after
            if cold:
                # Address order: jump to cold setup, CALL, skip cold
                # arm, cold setup, jump back to CALL, restore stack.
                before += bytes((0xeb, len(after)+7))
                end += bytes((0xeb, len(cold)+2)) + cold + B("eb") + struct.pack("b", -9-len(cold)-len(after))
            entry, (site,) = pe.caller(before.hex(), target, end.hex(), wide=True)
            if expected == "child":
                evidence = f" via +0x{site:x}" if target == fifth else f" rax@+0x{site:x} base@+0x{entry+4:x}"
                cases[entry] = "*(arg2+0x10)+0x4 read32" + evidence
            else:
                cases[entry] = (source + (f" rax@+0x{site:x}" if target == identity else "")) if expected else ""

    case(store + fork(B("90")), True)
    case(fork(store, store), True)
    case(fork(store), False)
    case(fork(store, B("48894c2420")), False)
    case(child + fork(save, save), "child")
    case(fork(child + save, child + save), False)
    case(b"", True, store)
    case(b"", False, store + B("c644242700"))
    case(store + fork(B("c644242800")), True)
    for conflict in ("668944241f", "c644242700", "4883ec08 4883c408", "ffd0", "41c60001"):
        case(store + fork(B(conflict)), False)
    case(store + B("85c9 75fc 85d2 7401 90"), False)
    case(store + B("85c9 7507 e802000000 eb05"), False)
    # A tail jump uses the existing return address.
    for offset in (32, 40):
        entry, _ = pe.caller(f"48895424{offset:02x} 85c9 7401 90", fifth, tail=True)
        cases[entry] = source if offset == 40 else ""

    pe.write(path)
    queries = [f"fields {ip:x}" for ip in cases]
    for compact in (False, True):
        rows = session(exe, path, *queries, *reversed(queries), compact=compact)
        for (ip, expected), row, warm in zip(cases.items(), rows, reversed(rows)):
            assert text(row) == text(warm), row
            accesses = [line for line in text(row) if "+0x4 read32" in line]
            assert accesses == ([expected] if expected else []), (hex(ip), row)


def pointer_joins(exe, path):
    from test_native_object_transfers import Orders
    from test_sys_core_dataflow import session, text

    pe, cases = Orders(), {}
    read = "arg1+0x10 read32"

    # The continuation follows the hot arm physically. Its only other
    # predecessor has a higher address and jumps over the return.
    def cold(hot, other, use="8b4010 c3", before=""):
        a, b, c = B(hot), B(other), B(use)
        branch = B(before + " 4585c0 75") + bytes((len(a)+len(c),))
        return pe.add(branch + a + c + b + B("eb") + struct.pack("b", -2-len(b)-len(c)))

    cases[cold("4889c8", "4889c8")] = [read]
    cases[cold("4889c8", "4889d0")] = ["one of {arg1, arg2}+0x10 read32"]
    for conflict in ("31c0", "b401", "4889d0 6689c0"):
        cases[cold("4889c8", conflict)] = []
    at = cold("4889c8", "4889c8", use="4585c9 480f45c2 8b4010 c3")
    cases[at] = [f"(cmovnz@+0x{at+11:x} ? arg2+0x10 : arg1+0x10) read32"]
    cases[cold("90", "90", before="488b4108")] = ["arg1+0x8 read64 ptr", "*(arg1+0x8)+0x10 read32"]
    at = cold("488b4108", "488b4108")
    cases[at] = ["arg1+0x8 read64", f"one of {{load@+0x{at+5:x}, load@+0x{at+13:x}}} *(arg1+0x8)+0x10 read32"]

    # The CALL has its own entry at the load. Only the conditional
    # branch executes MOV RAX,RCX before falling through to it.
    cases[pe.add("85d2 7406 e804000000 c3 4889c8 8b4010 c3")] = []
    for update, expected in (("ffc2", [read]), ("b401", [])):
        cases[pe.add("4889c8 85d2 7405 " + update + " 75fc 90 8b4010 c3")] = expected
    pe.write(path)
    queries = [f"fields {ip:x}" for ip in cases]
    for compact in (False, True):
        rows = session(exe, path, *queries, *reversed(queries), compact=compact)
        for (ip, expected), row, warm in zip(cases.items(), rows, reversed(rows)):
            assert text(row) == expected == text(warm), (hex(ip), row)


def local_inputs(exe, path):
    from test_native_object_transfers import Orders
    from test_native_origin_joins import session, text
    from test_sys_cleanup_exit import shared_landing

    pe, cases = Orders(), {}
    # Two local CALLs and an ordinary predecessor. Capture the inputs
    # before each CALL, never the callee's outgoing volatile values.
    def call_pair(a="", b="", ordinary="", read="8b4110"):
        first, second, normal = map(B, (a, b, ordinary))
        body = B("4585c0 74") + bytes([17+len(first)+len(second)])
        body += B("4585c9 74") + bytes([len(first)+6])
        for before, gap in ((first, len(second)+6), (second, 0)):
            body += before+b"\xe8"+struct.pack("<i", gap+1+len(normal))+b"\xc3"
        return pe.add(body+normal+B(read+" c3"))

    arg1 = ["arg1+0x10 read32"]
    cases[call_pair()] = arg1
    cases[call_pair("4889c8", "4889c8", "4889c8", "8b4010")] = arg1
    for change in ("4889d1", "31c9", "b501"):
        cases[call_pair(a=change)] = []
        cases[call_pair(b=change)] = []
        cases[call_pair(ordinary=change)] = []
    cases[call_pair("4889c8", "", "4889c8", "8b4010")] = []
    pe.write(path)
    queries = [f"fields {ip:x}" for ip in cases]
    for compact in (False, True):
        rows = session(exe, path, *queries, *reversed(queries), compact=compact)
        for (ip, expected), row, warm in zip(cases.items(), rows, reversed(rows)):
            assert text(row) == expected == text(warm), (hex(ip), row)

    # An exceptional entry bypasses the ordinary MOV EDX,5. A shared
    # read exposes its dynamic address on the normal edge only.
    shared = ["arg1[rdx*4]+0x8 read64 [normal path]"]
    for landing, prefix, load, expected in (
            (False, "", "", ["arg1+0x1c read64"]), (True, "", "", shared),
            (True, "ba05000000 eb00", "", shared),  # later read through RAX
            (True, "4883c430 5bc3 90", "", []),     # EH-only
            (True, "85c0 7403 4889d1", "", []),     # conflicting ordinary arms
            (True, "31c9 909090 eb00", "", []),     # ordinary arm clears RCX
            (True, "4883c120 90 eb00", "488b4110 90", ["arg1+0x30 read64 [normal path]"]),
            (True, "4883e920 90 eb00", "", ["arg1[rdx*4]-0x18 read64 [normal path]"]),
            (True, "4881c1 ffffff7f", "", []),       # displacement exceeds INT32_MAX
            (True, "ba05000000 eb00", "488b448908", [])):  # RCX is also the index
        data = shared_landing(landing)
        if prefix:
            data[0x20a:0x211] = B(prefix)
            data[0x216:0x21b] = B("8b4010 9090")
        if load:
            data[0x211:0x216] = B(load)
        path.write_bytes(data)
        for compact in (False, True):
            cold, = session(exe, path, "fields 1000", compact=compact)
            for view in ("explain 1000", "function-asm 1000"):
                _, fields, handlers = session(exe, path, view, "fields 1000", "handlers 1000", compact=compact)
                assert cold == fields, (prefix, cold, fields)
                assert bool(handlers["lines"]) == landing, handlers
            local = [row["text"] for row in cold["lines"] if 0x1011 <= row["rva"] < 0x1021]
            assert local == expected, (prefix, cold)


def landing_wrappers(exe, path):
    from test_native_origin_joins import session
    from test_native_throw_flow import branch
    from test_sys_cleanup_exit import shared_landing

    # Keep the CALL at +1074 while changing how the wrapper supplied RCX.
    # The observed load is at +1011 in the callee, regardless of query order.
    for setup, root, shift in (("", "arg1", 0), ("4889d1", "arg2", 0), ("488d4920", "arg1", 32),
                               ("31c9", "", 0), ("488b4908", "", 0)):
        prefix = B(setup)
        start = 0x1070-len(prefix)
        code = B("4883ec28")+prefix+branch(0xe8, 0x1074, 0x1000)+B("4883c428 c3")
        for landing in (False, True):
            data = shared_landing(landing)
            struct.pack_into("<I", data, 0x98+16, 0x10c0)
            data[start-0xe00:start-0xe00+len(code)] = code
            struct.pack_into("<II", data, 0x98+136, 0x2000, 24)
            struct.pack_into("<III", data, 0x40c, start, start+len(code), 0x2060)
            data[0x460:0x468] = B("0104010004420000")
            path.write_bytes(data)

            def site(page):
                return [row["text"] for row in page["lines"] if row["rva"] == 0x1011]

            def read(base, offset=0):
                if landing:
                    return [f"{base}[rdx*4]+0x{8+offset:x} read64 [normal path]"]
                return [f"{base}+0x{28+offset:x} read64"]

            queries = (f"fields {start:x}", "fields 1000", "explain 1000", "function-asm 1000")
            for compact in (False, True):
                parent, callee, *_ = session(exe, path, *queries, compact=compact)
                *_, other, warm = session(exe, path, *reversed(queries), compact=compact)
                assert parent == warm and callee == other, (parent, warm, callee, other)
                assert site(callee) == read("arg1"), callee
                if root:
                    assert site(parent) == read(root, shift), parent
                    assert "via +0x1000 at +0x1074" in parent["scope"], parent
                elif landing or setup == "31c9":
                    assert not site(parent), parent
                else:
                    assert site(parent) == ["*(arg1+0x8)+0x1c read64 via +0x1074"], parent


def ordinary_blocks(exe, path):
    from test_native_origin_joins import session
    from test_native_throw_flow import branch
    from test_sys_cleanup_exit import shared_landing

    prologue = B("56 53 4883ec28 4889cb 4889d6 48c74310 00000000")

    def check(code, handlers, arg, disp=16, backedge=False):
        data = shared_landing()
        struct.pack_into("<I", data, 0x98+16, 0x10c0)
        read = 0x1000+len(code)
        code += B("488b43") + bytes([disp])
        if backedge:
            code += B("85c0 75f8")
        code += B("4883c428 5b 5e c3")
        unwind = B("19 06 03 00 06 42 02 30 01 60 00 00 d0100000 ffff01")
        unwind += bytes([len(handlers), *handlers])
        data[0x200:0x200+len(code)] = code
        data[0x440:0x440+len(unwind)] = unwind
        struct.pack_into("<III", data, 0x400, 0x1000, 0x1000+len(code), 0x2040)
        path.write_bytes(data)
        for compact in (False, True):
            cold_page, _, warm = session(exe, path, "fields 1000", "explain 1000",
                                         "fields 1000", compact=compact)
            assert cold_page == warm, (code.hex(), cold_page, warm)

            def at(pc):
                return [r["text"] for r in warm["lines"] if r["rva"] == pc]

            assert at(0x100c) == ["arg1+0x10 write64; store 0x0"], warm
            expected = [f"arg{arg}+0x10 read64 [normal path]"] if arg else []
            assert at(read) == expected, (code.hex(), warm)

    # Keep RBX and RSI as separate roots through the protected call.
    # Only the normal return reaches 'before'. The handler joins at 'after'.
    cold = "4889c6 eb03 909090"
    for before, after, arg in (
            ("4889f3", "85c0 7403 4889c6", 2),  # taken and fall-through agree
            ("4889f3", "85c0 7503 4889c6", 2),
            ("", "85c0 7405 4889f3 eb03 4889f3", 2),  # two independent copies
            ("", "85c0 7505 4889f3 eb03 4889f3", 2),
            ("", "85c0 7405 4889f3 eb03 4889c6", 0),  # different roots
            ("", "85c0 7505 4889c6 eb03 4889f3", 0),
            ("", "85c0 7405 4889f3 eb03 4889c3", 0),  # one arm overwritten
            ("", "85c0 7505 4889c3 eb03 4889f3", 0),
            ("85c0 7403", "4889c6", 0),              # one arm bypasses the landing
            ("4889f3", "85c0 7405 e87b000000", 0),   # one arm crosses another CALL
            ("4889de 4883c310", "85c0 7403 4889f3", 0),  # same origin, different offsets
            ("4883c310 4889de", "85c0 7503 4889f3", 1),
            ("4889f3", "", 2), ("4889f3", "4889c6", 2), ("4889f3", cold, 2),
            ("", "4889f3", 2), ("", cold, 1), ("4883c310", cold, 1),
            ("85c0 7405 4889f3 eb03 4889f3", "4889c6", 2),
            ("85c0 7403 4889f3", "4889c6", 0),  # conflicting ordinary predecessors
            ("4889f3", "4889c3", 0), ("4889f3", "b701", 0),  # RBX and BH writes
            ("4889f3", "488b1b", 0),            # no second dereference
            ("4889f3", "call", 0)):
        code = prologue + branch(0xe8, 0x1014, 0x10a0) + B(before)
        landing = len(code)
        code += branch(0xe8, 0x1000+landing, 0x10a0) if after == "call" else B(after)
        check(code, [20, 5, landing, 0], arg, 0 if before.startswith("4883c310") else 16)

    # A backedge not yet processed cannot supply the same witness.
    code = prologue + branch(0xe8, 0x1014, 0x10a0) + B("4889c6")
    check(code, [20, 5, 25, 0], 0, backedge=True)

    # Identical RBX values reached through distinct landing pads are
    # not a single normal-return condition. One shared landing is.
    code = prologue + B("85c0 7407") + branch(0xe8, 0x1018, 0x10a0) + B("eb06")
    code += branch(0xe8, 0x101f, 0x10a0) + B("90")
    check(code, [24, 5, 29, 0, 31, 5, 36, 0], 0)
    check(code, [24, 5, 37, 0, 31, 5, 37, 0], 1)

def field_transfers(exe, path):
    from test_native_object_transfers import Orders
    from test_sys_core_dataflow import session, text

    pe = Orders()
    fifth = pe.add("488b442428 8b4004 c3")
    register = pe.add("8b410c c3")
    load, store = "488b4210 ", "4889442420"
    cases = {}

    def transfer(prefix, ok, after=""):
        start, (site,) = pe.caller(prefix + store, fifth, after, wide=True)
        cases[start] = [f"*(arg2+0x10)+0x4 read32 via +0x{site:x}"] if ok else []

    # Only the non-null arm passes the loaded child. Stores and calls
    # on the exit arm cannot kill it. Rejoining the arm changes this.
    for op in ("418912", "f3a4", "ffd3"):
        size = len(B(op))
        transfer(load + f"4885c0 75{size+2:02x} {op} eb0a ", True)
        transfer(load + f"4885c0 75{size:02x} {op} ", False)
    # The store or CALL is also a local call target. A genuine loop,
    # unlike a backwards jump from a cold arm, cannot close this proof.
    for disp in (2, 7):
        transfer(load + f"4885c0 7507 e8{disp:02x}000000 eb0a ", False)
    transfer(load + "4885c0 7502 ebf9 ", False)
    transfer("eb0c ", True, "eb06 488b4210 ebee")
    transfer("85c9 750c ", False, "eb06 488b4210 ebee")
    transfer("eb0c ", False, "eb09 488b4210 418912 ebeb")
    transfer(load + "4885c0 750c ", True, "eb05 4889d2 ebef")
    transfer(load + "4885c0 750c ", False, "eb05 418912 ebef")
    # The wide caller reserves 0x58 bytes. MOVUPS and a single-byte
    # store can end on the boundary, never cross it or touch a home.
    for write, ok in (("0f11442448", True), ("0f11442449", False), ("c644245700", True),
                      ("c644245800", False), ("c644246000", False), ("c64424ff00", False)):
        transfer(load + "4885c0 740f " + write, ok)
    for size in (46, 47):
        transfer(load + "90 "*size, size == 46)

    # Two independent sample quotas. The caller saves its source in
    # RBX, restored after both groups, and uses unrelated helpers.
    for regs, slots in ((33, 1), (1, 33)):
        body = bytearray.fromhex("4989e3 53 4883ec50 4889cb 8b4104")
        sites = []
        for setup, target, n in (("4889d9", register, regs), ("31c9 48895c2420", fifth, slots)):
            sites.append(pe.next + len(body) + len(B(setup)))
            for _ in range(n):
                body += B(setup)
                body += direct(0xe8, pe.next + len(body), target)
        start = pe.add(body + B("4883c450 5b c3"), 36)
        cases[start] = [f"arg1+0x{off:x} read32 via +0x{site:x}" + (" x32" if n > 32 else "")
                        for site, off, n in zip(sites, (12, 4), (regs, slots))]

    pe.write(path)
    queries = [f"fields {ip:x}" for ip in cases]
    for compact in (False, True):
        rows = session(exe, path, *queries, *reversed(queries), compact=compact)
        for (ip, expected), row, warm in zip(cases.items(), rows, reversed(rows)):
            assert text(row) == text(warm), row
            assert [line for line in text(row) if " via " in line] == expected, (hex(ip), row)
            if not compact:
                assert ("callee budget" in row["scope"]) == (len(expected) == 2), row


def stack_suffix(exe, path):
    from test_native_stack_calls import LEAF, FIFTH, SIXTH, REGS

    # The callee consumes five arguments. A sixth must be corroborated
    # by a second caller, remain live and fit the 16-step setup window.
    peer = FIFTH + B("8364242800") + REGS
    for middle, valid in ((B("90")*10, True), (B("90")*11, False),
                          (B("c644242b01"), False), (B("c644242c01"), True),
                          (B("8b442428"), False), (B("85ff 7401 90"), False)):
        first = SIXTH + middle + FIFTH + REGS
        row, _ = view(exe, path, LEAF, [first, peer])
        assert ("sub_1000(" in row and "mem32[rsp+40]=9)" in row) == valid, row


def sparse_stack(exe, path):
    # The callee reads RCX, R9D and the fifth slot. It never sees a
    # value in RDX or R8, so the physical list must remain sparse.
    load = "8b442428 "
    prefix = "4889d9 41b902000000 "
    fifth = "c7442420 07000000 "
    join = "85ff 7401 90 "

    def sparse(setup, source=load):
        target = bytes.fromhex(source + "0301 4401c8 c3")
        cold, full = submissions(exe, path, target, bytes.fromhex(prefix + setup))
        assert "sub_1000(" not in cold + full
        return cold

    assert "[in rcx,r9d=2,mem32[rsp+32]=7@+0x101d]" in sparse(fifth + join)
    for extra in ("c644242301", "4889442421", "89442428", "ffd6", "488903", "664489442420"):
        assert "mem32[rsp+32]" not in sparse(fifth + extra + join), extra
    for source in ("0fb6442429 ", "8b442430 ", "c744242801000000 8b442428 "):
        assert "mem32[rsp+32]" not in sparse(fifth + join, source), source

    # Equal values can meet at a join, independent stores cannot share
    # one writer IP. A bypassed store cannot supply any stack fact.
    split = "85db740a " + fifth
    assert "mem32[rsp+32]=7]" in sparse(split + "eb08 " + fifth + "90")
    assert "mem32[rsp+32]]" in sparse(split + "eb08 c7442420 08000000 90")
    assert "mem32[rsp+32]" not in sparse(split + "eb01 90 90")

    # Independent writers may agree on a live register without
    # identifying a unique store. The store widths must agree too.
    same = B("89442420")
    target = B(load + "0301 4401c8 c3")
    for right, suffix, valid in ((same, b"", True), (same, B("b001"), False),
                                 (same, B("0f45c7"), False), (same + B("89f0"), b"", False),
                                 (B("89742420"), b"", False), (B("4889442420"), b"", False)):
        setup = B(prefix) + fork(same, right) + suffix + B("90")
        for page in submissions(exe, path, target, setup):
            call = next(line for line in page.splitlines() if "call +0x1000" in line)
            assert ("mem32[rsp+32]=eax]" if valid else "mem32[rsp+32]]") in call, call

    pointer = bytes.fromhex("488b442428 480301 4c01c8 c3")
    setup = bytes.fromhex("4889d9 4989f1 488d442438 4889442420 " + join)
    cold, full = submissions(exe, path, pointer, setup)
    assert "[in rcx,r9,mem64[rsp+32]=rsp+56@+0x101f]" in cold, cold
    assert "[in rcx,r9,mem64[rsp+32]=rsp+56]" in full, full

    # The fifth argument already appears in the local setup. A
    # focused query must refine its source there, without appending
    # another version for the same physical store.
    target = B("488b442428 480301 4803c2 4401c0 4401c8 85c0 7402 ffe3 c3")
    for load, source in (("488d0566000000", "image+0x109b"), ("488b4310", "[rbx+16]")):
        setup = B("4889f2 4889442428 31c0 " + load + " 4889442420 41b902000000 41b803000000 4889d9")
        cold, full = submissions(exe, path, target, setup)
        assert cold.count("mem64[rsp+32]") == 1 and "[in rdx=rsi]" in cold, cold
        assert f"mem64[rsp+32]={source}@+" in cold, cold
        assert full.count("mem64[rsp+32]") == 1 and "sub_1000(" not in full, full


def updated_inputs(exe, path):
    # The slow arm exceeds the ordinary input budget. Independent
    # callers agree on a three-register bank, never on the local value.
    target = B("488b01 4801d0 4c01c0 85c0 7501 c3 4531c9 660fefc0 660fefc9 660fefd2 660fefdb")
    target += B("740190")*530 + B("31c0 c3")
    peer = B("4889d9 4889f2 41b823000000")

    def supplied(update, expected):
        setup = B("ffd6 488d540318 " + update + " 4889d9")
        for page in submissions(exe, path, target, peer, peer, setup):
            assert ("sub_1000(" in page) == expected, (update, page)

    setter = "41b84a000000 "
    for update in ("4929c0", "4901c0", "4d89c0", "4589c0", "4d8d00", "458d00", "674d8d00"):
        supplied(setter + update, True)
        supplied(update, False)
    for prefix in ("6641b80200", setter + "450f45c1", setter + "664189c0", "85ff7406 " + setter):
        supplied(prefix + " 4929c0", False)
    for extra in ("41b901000000", "c744242001000000"):
        supplied(setter + "4929c0 " + extra, False)


def object_tails(exe, path):
    first, other = B("4889d9"), B("4889f9")
    for load, closes in (
            ("ff6108", True), ("488b4108 ffe0", True), ("488b01 488b4008 ffe0", True),
            ("488b4108 4989c3 31c0 41ffe3", True), ("488b4108 89c0 ffe0", False),
            ("488b4108 04ff ffe0", False), ("488b4108 4801c8 ffe0", False),
            ("488b01 488d04c8 ffe0", False), ("488b04c9 ffe0", False),
            ("488b01 488b04c8 ffe0", False), ("488b01 488b04c8 488b4008 ffe0", True),
            ("488b01 488d04c8 488b4008 ffe0", True), ("488b01 ff24c8", False)):
        arm = B(load)
        for guard in (False, True):
            body = B("4885c9 74") + bytes([len(arm)]) + arm + B("31c0 c3") if guard else arm
            for page in submissions(exe, path, body, first, other):
                assert ("sub_1000(" in page) == closes, (load, guard, page)

    # A full-width callback read through one ordinary global slot
    # survives copies. It gives no address or layout after arithmetic,
    # narrowing or when the image only supplies a local code label.
    for change, slot, closes in (("", "other", True), ("4989c3 4c89d8", "other", True),
                                 ("89c0", "other", False), ("4883c008", "other", False),
                                 ("", 0, False), ("", 0x1002, False)):
        arm = B("488b05") + struct.pack("<i", 0x2200-0x100c) + B(change+" ffe0")
        body = B("4885c9 74") + bytes([len(arm)]) + arm + B("31c0 c3")
        for page in submissions(exe, path, body, first, other, callback=slot):
            assert ("sub_1000(" in page) == closes, (change, slot, page)

    # Two identical preparations are not independent proof of arity.
    # A computed local destination can read a third, unprepared register
    # even though a separate path reaches the ordinary return.
    for jump, setup in (("89d0 4801c8 ffe0", "488d0d ba01000000"),
                        ("ff24d1", "488d0d ba01000000"),
                        ("89d0 ffe0", "488d15 b909000000")):
        arm = B(jump)
        body = B("85c9 74") + bytes([len(arm)]) + arm + B("31c0 c3")
        body = body.ljust(64, b"\xcc") + B("89c8 4401c0 c3")
        def prepare(at):
            head, value = setup.split()
            dest = 0x2000 if jump == "ff24d1" else 0x1040 - (jump != "89d0 ffe0")
            return B(head) + struct.pack("<i", dest-at-11) + B(value)
        for page in submissions(exe, path, body, prepare(0x1050), prepare(0x1070)):
            assert "sub_1000(" not in page, (jump, page)


def dispatch_inputs(exe, path):
    from test_d_abi import table_call

    # Ordinary discovery can reach the default, without visiting
    # the final arm. The caller only freshly defines the selector.
    def inspect(arm="89c8 c3", last=0x1060, group="b903000000"):
        body = bytearray(b"\xcc"*512)
        head = B("89c8 83f803 7739 89c0 4c8d1d")
        head += struct.pack("<i", 0x2018-0x1000-len(head)-4) + B("49630483 4c01d8 ffe0")
        body[:len(head)] = head
        for at, code in ((0x40, "89c8 c3"), (0x50, "8d4101 c3"), (0x60, arm)):
            data = B(code)
            body[at:at+len(data)] = data
        return table_call(exe, path, body, "01000000", B(group), (0x1040, 0x1050, 0x1040, last))

    assert inspect() == "sub_1000(3)"
    assert inspect("89c8 01d0 c3", group="b903000000 ba13000000") == "sub_1000(3,edx=19)"
    for arm in ("89c8 4401c0 c3", "89c8 4401c8 c3", "f30f2cc2 c3", "89c8 03442428 c3"):
        row = inspect(arm)
        assert "sub_1000(" not in row and "ecx=3" in row, (arm, row)
    # An indexed store does not consume incoming bytes. It must
    # not erase evidence of a subsequent read, directly or via a
    # borrowed address, on just one of the table's arms.
    def stored(suffix):
        return inspect("4883ec28 c644042001 89c8 " + suffix + " 4883c428 c3")

    assert stored("") == "sub_1000(3)"
    for suffix in ("01d0", "4401c0", "f30f2cc2", "03442450", "03442457",
                   "03440420", "488d542450 480302", "488d442450 48890424 488b0424 480300"):
        row = stored(suffix)
        assert "sub_1000(" not in row and "ecx=3" in row, (suffix, row)

    for target in (0x1061, 0x1200, 0x5000):
        row = inspect(last=target)
        assert "sub_1000(" not in row and "ecx=3" in row, (target, row)


def table_spill_inputs(exe, path):
    from test_native_stack_calls import FRAME
    from test_native_call_inputs import add_crt_import

    # The third pointer is never read until after a fixed-arity CRT
    # call on one switch arm. The other arms must not invent its use.
    def project(slot=0x30, before="", after="", vary="", reload="488b4c2438",
                use="488901", module="ucrtbase.dll"):
        pre, unwind, post = FRAME
        table = 0x2018
        body = bytearray(b"\xcc"*512)
        head = pre+B(f"4c894424{slot:02x} 488b02 8b01 83f803")
        head += B("77")+struct.pack("b", 0x40-len(head)-2)+B("89c0 4c8d1d")
        head += struct.pack("<i", table-0x1000-len(head)-4)+B("49630483 4c01d8 ffe0")
        body[:len(head)] = head
        tail = B("31c0")+post
        body[0x40:0x40+len(tail)] = body[0x50:0x50+len(tail)] = tail
        arm = B("31c9 "+before+" ff15")
        arm += struct.pack("<i", 0x2160-0x1060-len(arm)-4)
        arm += B(after+f" 488b4424{slot:02x} 488b00 ")+post
        body[0x60:0x60+len(arm)] = arm

        # An independent call has the entry pointer. At the join the
        # other arm reloads and dereferences a pointer via a local.
        group = B("488d542420 4c8d442428")
        code = pre+B("48894c2438 85c0 74")+bytes([len(group)+len(post)+5])+group
        first = 0x1200+len(code)
        code += direct(0xe8,first,0x1000)+post
        carried = B("41b902000000 "+reload+" "+use+" 85c0 7401 90")
        code += B("85c0 74")+bytes([len(carried)])+carried+B(vary)+group
        second = 0x1200+len(code)
        code += direct(0xe8,second,0x1000)+post
        data, _ = program([body, code])
        struct.pack_into("<I", data, 0x98+16, 0x1200)
        data += struct.pack("<4i", *(dest-table for dest in (0x1040,0x1050,0x1040,0x1060)))
        struct.pack_into("<III", data, 0x98+240+48, 40, 0x2000, 40)
        append_unwind(data, [unwind, unwind])
        add_crt_import(data, module, "free")
        path.write_bytes(data)
        queries = [f"explain call:rva:{site:x} 1" for site in (second, first, second)]
        last, _, again = map(text, run(exe, path, queries, mode="--session-compact"))
        assert last == again
        return last

    expected = "sub_1000(rcx,rdx=rsp+32,rsp+40)"
    assert project() == expected
    for args in (dict(slot=0x18), dict(after="4889442430"), dict(after="c644243701"),
                 dict(before="488d4c2430"), dict(before="f30f2cc3"), dict(before="4403442470"),
                 dict(reload="8b4c2438"), dict(reload="488b4c2418"), dict(use=""),
                 dict(use="488901 b101"), dict(vary="41b901000000"), dict(module="plugin.dll")):
        row = project(**args)
        assert "sub_1000(" not in row, (args, row)
    assert project(before="4401c8") == expected[:-1]+",r9d)"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        updated_inputs(sys.argv[1], Path(tmp) / "updated-inputs.dll")
        object_tails(sys.argv[1], Path(tmp) / "object-tails.dll")
        dispatch_inputs(sys.argv[1], Path(tmp) / "dispatch-inputs.dll")
        table_spill_inputs(sys.argv[1], Path(tmp) / "table-spill.dll")
        carried_uses(sys.argv[1], Path(tmp) / "uses.dll")
        repeated_scalars(sys.argv[1], Path(tmp) / "repeated.dll")
        copied_bytes(sys.argv[1], Path(tmp) / "copies.dll")
        competing_writes(sys.argv[1], Path(tmp) / "windows.dll")
        joined_windows(sys.argv[1], Path(tmp) / "joined.dll")
        cold_assignments(sys.argv[1], Path(tmp) / "cold.dll")
        home_and_vector_saves(sys.argv[1], Path(tmp) / "homes.dll")
        recursive_frames(sys.argv[1], Path(tmp) / "recursive.dll")
        shared_preparation(sys.argv[1], Path(tmp) / "setup.dll")
        field_assignments(sys.argv[1], Path(tmp) / "field-assignments.dll")
        joined_field_slots(sys.argv[1], Path(tmp) / "joined-fields.dll")
        pointer_joins(sys.argv[1], Path(tmp) / "pointer-joins.dll")
        local_inputs(sys.argv[1], Path(tmp) / "local-inputs.dll")
        landing_wrappers(sys.argv[1], Path(tmp) / "landing-wrappers.dll")
        ordinary_blocks(sys.argv[1], Path(tmp) / "ordinary-blocks.dll")
        field_transfers(sys.argv[1], Path(tmp) / "field-transfers.dll")
        stack_suffix(sys.argv[1], Path(tmp) / "suffix.dll")
        sparse_stack(sys.argv[1], Path(tmp) / "sparse.dll")
