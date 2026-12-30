"""Win64 stack extents in synthetic PE bodies. Never execute the fixtures."""

import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import direct
from test_native_callsite import run, text
from test_native_stack_calls import B, FIFTH, LEAF, REGS, SIXTH, fork, view


# Preserve R13 and RDI in the caller's unwind record.
FRAME = (B("4155 57 4883ec48"), "01070300 0782 0370 02d0 0000", B("4883c448 5f 415d c3"))
GROUP = FIFTH + REGS
SAVE = B("4c896c2428")
ARMS = SAVE+B("4531ed"), SAVE+B("41bd01000000")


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
        body = text(run(exe, path, ["explain 1020 128"], mode="--session-compact")[0])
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
    for mode in ("--session", "--session-compact"):
        for result in run(exe, path, queries+queries[::-1], mode=mode):
            row = text(result)
            assert row.count("mem64[rsp+32]") == 1 and copy in row, row


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        physical_prefix(Path(sys.argv[1]).resolve(), Path(temp) / "stack-evidence.dll")
        extended_inputs(Path(sys.argv[1]).resolve(), Path(temp) / "extended-inputs.dll")
    print("[PASS] Win64 stack evidence")
