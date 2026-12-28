"""Win64 register-only calls. The machine code is inspected, never run."""
from pathlib import Path
import sys
import tempfile

from test_native_stack_calls import B, NAME, REGS, FIFTH, fork, view, expect

RESET = B("ff5308")
R9 = REGS[14:]
TRIPLE = REGS[:14]
VEC = B("f20f100e")


def register_joins(exe, path):
    # Load a field before updating it. Returning the receiver on
    # one arm must not make that argument a hidden destination.
    method = B("8b4104 01d0 4401c0 894104 85ff 7404 4889c8c3 31c0c3")
    copy = B("ba04000000 4889d9 41b803000000")
    for setup in (TRIPLE, fork(TRIPLE, copy), fork(TRIPLE, TRIPLE)):
        rows = view(exe, path, method, [RESET+setup])
        expect(rows, [True])
        assert "rbx" in rows[0] or "rcx" in rows[0], rows
    for setup in (TRIPLE+R9, TRIPLE+FIFTH, TRIPLE+B("0f57db"),
                  TRIPLE+B("f20f100b"), TRIPLE+fork(R9)):
        expect(view(exe, path, method, [RESET+setup]), [False])
    # An unrelated temporary in a predecessor must not outlive
    # a complete newer preparation. Assigning an extra argument on
    # even one incoming edge to the call is materially different.
    # An unread final integer could be a real, unused input. Give
    # the successful case an unambiguous outside declaration.
    expect(view(exe, path, method, [RESET+R9+fork(TRIPLE, copy)]), [False])
    label = "_Z6insertPiii"
    rows = view(exe, path, method, [RESET+R9+fork(TRIPLE, copy)], linkage=label)
    assert "insert(" in rows[0], rows
    for variant in (copy+R9, R9+copy, copy+B("0f57c0")):
        expect(view(exe, path, method, [RESET+fork(TRIPLE, variant)]), [False])

    # An alternative definition visible on just one arm cannot
    # overwrite the literal for the other arm.
    rows = view(exe, path, method, [RESET+TRIPLE+fork(B("ba05000000"))])
    assert "edx=5" not in rows[0] and "edx=4" not in rows[0], rows


def empty(exe, path):
    target = B("8b05faffffff 83c002 c3")
    gap = b"\x90"*67
    for reset in (RESET, fork(RESET, RESET)):
        for prefix in (gap, B("85ff 7401 90")+gap):
            rows = view(exe, path, target, [reset+prefix])
            assert NAME+")" in rows[0], rows
    for extra in (REGS[:3], B("31c9"), B("b109"), B("0f57c0"), FIFTH, fork(B("b907000000"))):
        rows = view(exe, path, target, [RESET+extra+gap])
        assert NAME+")" not in rows[0], rows

    for spent in (B("4889d9 8b01"), B("8b16 01d0"), B("f20f1003 f20f2cc0")):
        rows = view(exe, path, target, [RESET+spent+gap])
        assert NAME+")" in rows[0], (spent, rows)
        rows = view(exe, path, target, [RESET+spent+fork(B("8b16"))+gap])
        assert NAME+")" not in rows[0], (spent, rows)

    # An immediate call after another can still consume the home
    # space, a forwarded register or an external callback. Absence
    # of visible setup alone is not a zero-argument prototype.
    for body in ("8b01 c3", "8b442428 c3", "f20f2cc1 c3", "8b442408 c3",
                 "85ff 7403 8b01c3 31c0c3", "48ffe0"):
        rows = view(exe, path, B(body), [RESET+gap])
        assert NAME+")" not in rows[0], (body, rows)


    # A saved object may be the receiver of an empty out-of-line
    # destructor. No name is available and RET consumes no bytes.
    for prep in (B("48894c2428"), B("4889ce"), B("0f28f0"), B("488901 48894c2428")):
        rows = view(exe, path, B("c3"), [prep])
        assert NAME+")" not in rows[0], (prep, rows)

    # The saved value is also live across calls to independent
    # getters. Require both a new result and an actual use of it.
    for prep in (B("4889ce"), B("0f28f0")):
        take = B("488b18")
        for getter in (B("488b05f9ffffff c3"), B("48c7c0ffffffff c3")):
            rows = view(exe, path, getter, [prep, prep], after=take)
            assert all(NAME+")" in row for row in rows), rows
        for body in ("c3", "85db 7405 b801000000 c3", "8b01 c3"):
            rows = view(exe, path, B(body), [prep], after=take)
            assert NAME+")" not in rows[0], (body, rows)


def scalars(exe, path):
    # A scalar copied through a full XMM register is still only one
    # argument. A duplicated integer alternative must remain ambiguous.
    target = B("0f28e1 f20f2cc4 0301 4401c0 c3")
    active = REGS[:3]+VEC+REGS[8:14]
    for prep in (active, fork(active, VEC+REGS[:3]+REGS[8:14])):
        rows = view(exe, path, target, [RESET+prep])
        expect(rows, [True])
        assert "xmm1" in rows[0], rows
    for prep in (active+R9, active+FIFTH, active+REGS[3:8], active+B("66480f7eca"),
                 REGS[:3]+B("f30f100e")+REGS[8:14]):
        expect(view(exe, path, target, [RESET+prep]), [False])


def nested_consumers(exe, path):
    # The second argument is untouched by the wrapper. The return
    # value from its helper and a load through the first argument
    # contribute separately. Exercise all three views in both orders.
    from test_native_call_inputs import direct

    def invoke(body, setups, before=b""):
        head = B("53 4883ec20 4889cb")+before
        tail = B("0303 4883c420 5b c3")
        child = 0x1000+((len(head)+5+len(tail)+15)//16)*16
        target = head+direct(0xe8, 0x1000+len(head), child)+tail
        return view(exe, path, target, setups, children=[body], target_unwind="01050200 0532 0130")

    pair = REGS[:8]
    integer = B("89d0 83c007 c3")
    skipped = B("4889d9")
    sources = [RESET+pair, RESET+fork(pair, pair), RESET+skipped, RESET+pair+FIFTH]
    rows = invoke(integer, sources)
    expect(rows, [True, True, True, False])
    assert "edx" in rows[2] and "entry.edx" not in rows[2] and "edx=4" not in rows[2], rows
    assert "4" in rows[0], rows
    # Reordering the arguments changes their physical location at
    # the child. Killing an input before that move loses it.
    moved = B("4489c0 83c007 c3")
    rows = invoke(moved, sources, B("4189d0 31d2"))
    expect(rows, [True, True, True, False])
    assert "edx" in rows[2] and "entry.edx" not in rows[2] and "edx=4" not in rows[2], rows
    rows = invoke(moved, [RESET+pair], B("31d2 4189d0"))
    expect(rows, [False])

    # The two positions are known. An intervening call kills the
    # entry values, even on only one branch. At those sites only
    # the register at the call itself remains a valid name.
    available = [RESET+pair, RESET+fork(pair, pair), B("4889ce"), RESET, fork(RESET)]
    rows = invoke(integer, available)
    expect(rows, [True]*5)
    assert "entry.edx" in rows[2] and "entry.rcx" in rows[2], rows
    for row in rows[3:]:
        assert "edx" in row and "rcx" in row and "entry." not in row and "edx=4" not in row, rows
    # Preserve the scalar bank when the numeric consumer is downstream.
    fp = B("f20f2cc1 c3")
    fp_group = skipped+VEC
    rows = invoke(fp, [RESET+fp_group, RESET+fork(fp_group, fp_group), RESET+pair])
    expect(rows, [True, True, False])
    assert "xmm1" in rows[0], rows


def indexed_temporaries(exe, path):
    # Copy part of a scalar through its home or a private slot. A
    # symbol-free loop tests pointer equality or an integer counter.
    # Only the known caller's exact length proves which bytes it uses.
    def caller(length):
        return REGS[:8]+B("41b8")+length.to_bytes(4, "little")

    def loop(body):
        return body+B("75")+bytes([256-len(body)-2])

    # end = entry.rcx + length. An unknown starting address does not
    # prevent comparing the two cursors at equal offsets.
    def cursors(tail=B("4c39c1")):
        read = B("89542410")
        start = B("4589c0 4a8d44040f 4901c8")
        body = B("0fb610 48ffc1 48ffc8 8851ff")
        return read+start+loop(body+tail)+B("31c0 c3")

    # An RSP-relative private slot under a volatile PUSH. Read the
    # copied word in the opposite order and count down in a GPR.
    private = (B("50 89542404 4589c0 31c0") +
               loop(B("0fb6540404 881401 48ffc0 41ffc8"))+B("4883c408 31c0 c3"))
    for target, unwind in ((cursors(), "01000000"), (private, "01010100 01020000")):
        # Zero wraps in this bottom-tested loop. Five reaches at
        # least one byte outside the store. Include mixed CFG arms.
        setups = [caller(i) for i in (5, 1, 4, 2, 0)]
        setups += [fork(caller(2), caller(4)), fork(caller(3), caller(3)), caller(1)+FIFTH]
        rows = view(exe, path, target, setups, target_unwind=unwind)
        expect(rows, [False, True, True, True, False, False, True, False])
        for i in (1, 2, 3):
            assert str((1, 4, 2)[i-1]) in rows[i], rows
    # Comparing unrelated pointers, corrupting the home before
    # the load, or replacing the selector on one arm proves no copy.
    for target in (cursors(B("4c39cb")), cursors().replace(B("89542410"), B("89542418"))):
        expect(view(exe, path, target, [caller(4)]), [False])


def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        for test in (register_joins, empty, scalars, indexed_temporaries, nested_consumers):
            test(exe, Path(tmp)/(test.__name__+".exe"))


if __name__ == "__main__":
    main(sys.argv[1])
