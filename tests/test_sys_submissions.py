"""Win64 stack calls with late reads, forwarded integers and mixed-entry scalar joins."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import append_unwind, direct, pe_call
from test_native_callsite import run, text
from test_native_coff import fixture
from test_native_query import program
from test_native_stack_calls import B, FIFTH, FRAME, VIA, fork
from test_sys_core_abi import chain_view


def anchored(exe, path, entry, pc):
    hit = f"explain call:rva:{pc:x} 1"
    whole = f"explain {entry:x} 48"
    a, b, c, d, e = [text(r) for r in run(exe, path, [hit, whole, hit, whole, hit],
                                          mode="--session-compact")]
    assert a == c == e and b == d
    return a, b


def shifted_constructor(exe, path):
    # Complete/base constructor aliases. Keep RCX, move the second
    # input to R9, then insert two new arguments (RDX and R8).
    names = tuple("_ZN7grammar7CounterC"+n+"EPviyPvPy" for n in "12")
    head = B("4883ec38 48c744242809000000 48c744242007000000")
    ctor = B("4883ec28 488911 44894108 4c894910 488b442450 48894118 ff542458 4883c428 c3")

    def view(move, insert=B("41b802000000 ba04000000")):
        src = head + move + insert
        pc = 0x1000 + len(src)
        caller = src + direct(0xe8, pc, 0x1060) + B("4883c438 c3")
        data = fixture([(name, 0x60) for name in names])
        data[0x200:0x200+len(caller)] = caller
        data[0x260:0x260+len(ctor)] = ctor
        struct.pack_into("<6I", data, 0x400, 0x1000, 0x1000+len(caller), 0x2040,
                         0x1060, 0x1060+len(ctor), 0x2048)
        data[0x440:0x450] = B("01040100 04620000 01040100 04420000")
        path.write_bytes(data)
        return anchored(exe, path, 0x1000, pc)

    move = B("4989d1")
    for ok in (move, fork(move, move)):
        single, whole = view(ok)
        assert "sub_1060(entry.rcx," in single and "sub_1060(" in whole, (single, whole)
        assert "entry.rdx" in single and "rsp+32]=7" in single and "rsp+40]=9" in single
    for bad in (B("4989c9"), B("4189d1"), B("41b909000000"), move+B("4d87c8"),
                fork(move), fork(move, B("4989c9")), move+B("41b101")):
        assert all("sub_1060(" not in row for row in view(bad)), bad.hex()
    assert all("sub_1060(" not in row for row in view(move, B("41b802000000")))


def scalar_join(exe, path):
    # Read the incoming double on the base (nonrecursive) path.
    # An arm of the join replaces it. Both predecessors must cover
    # the same low lanes without a call or a competing GPR.
    start = B("4883ec38 f20f2cc1 03442460 0301 4401c0 4401c8 85c0")
    end = B("31c0 4883c438 c3")

    def view(choice):
        setup = choice + VIA
        pc = 0x1000 + len(start) + 2 + len(setup)
        arm = setup + direct(0xe8, pc, 0x1000)
        data, entries = program([start+bytes([0x74, len(arm)])+arm+end, B("31c0 c3")])
        struct.pack_into("<I", data, 0x98+16, entries[1])
        append_unwind(data, ["01040100 04620000", "01000000"])
        path.write_bytes(data)
        return anchored(exe, path, 0x1000, pc)

    for op in ("f20f100f", "0f28ce", "0f57c9"):
        single, whole = view(fork(B(op)))
        assert "sub_1000(rcx,xmm1.f64," in single and "sub_1000(" in whole, (op, single, whole)
    for op in ("f30f100f", "ffd3", "31d2", "f20f100f 31d2"):
        assert all("sub_1000(" not in row for row in view(fork(B(op)))), op


def late_slot(exe, path):
    # The cheap probe sees two positions before exhausting its budget.
    # A closed entry walk must observe each later use independently.
    unwind = "01040100 04420000"
    setup = B("4889d9 4889fa 4989e8 4d89e1")
    head = B("4883ec28 488b01 490300") + B("90")*804

    def check(parts, valid, args=setup+FIFTH):
        row, = chain_view(exe, path, parts, [args])
        assert ("sub_1000(" in row) == valid, row
        if valid:
            assert "rdx=rdi" in row and "mem32[rsp+32]=7" in row, row

    direct_use = [(head+B("480302 490301 03442450 4883c428 c3"), unwind)]
    check(direct_use, True)
    for args in (setup+B("88442420"), setup+FIFTH+B("89442428"),
                 setup+fork(FIFTH), setup+FIFTH+B("660f6ec2")):
        check(direct_use, False, args)

    # RDX reaches a second helper in R8. A transport alone cannot
    # establish consumption, even if a different register is read.
    front = head+B("490301 03442450 89442420")
    base = 0x1000 + len(front)
    back = B("03442420 4883c428 c3")
    dest = (base+5+len(back)+15) & ~15
    callee = front+direct(0xe8, base, dest)+back
    mid = B("4883ec28 4989d0 31d2")
    mid += direct(0xe8, dest+len(mid), dest+32)+B("4883c428 c3")
    for op, valid in (("498b00", True), ("418b00", True), ("488b02", False),
                      ("31c0", False), ("4c89c3 31c0", False)):
        check([(callee, unwind), (mid, unwind), (B(op+" c3"), "01000000")], valid)



def carried(exe, path):
    put = B("660fefc0 b907000000")
    first = 0x1020+4+len(put)

    def show(after, other="89c8 c3", initial="89c8 c3"):
        return pe_call(exe, path, [B(initial), B(other)], put.hex(),
                       slots=(0x1000, 0x1020), after=after.hex())

    # Either load a new value or preserve the default across a leaf.
    # Consumption may be an arithmetic use of the destination or a
    # later explicit store. The old setter must remain visible.
    cond = B("85ff 7404 f20f1007")
    read = B("f20f59c6 f20f1103")
    second = direct(0xe8, first+5+len(cond), 0x1010)
    several = b"".join(direct(0xe8, first+5*i+len(cond), 0x1010) for i in range(1, 5))
    for good in (cond+read, cond+second+cond+read, cond+several+cond+read,
                 cond+second+cond+B("f20f1103"), cond+B("90")*26+read):
        result = show(good)
        assert "xmm0=0" in result and "sub_1000(" in result, result
    for bad in ("f20f1007", "f30f10c6", "c5fc77", "ffd7", "0f57c0", "f20f10c6"):
        result = show(cond+B(bad)+read)
        assert "sub_1000(" not in result, (bad, result)
    for clobber in ("0f57c0 89c8 c3", "85c9 7403 0f57c0 89c8 c3", "c5fc77 89c8 c3"):
        after = cond+second+cond+read
        for result in (show(after, clobber), show(after, initial=clobber)):
            assert "sub_1000(" not in result, (clobber, result)


def terminal_peer(exe, path):
    # An exact final breakpoint or NOP can terminate a second
    # independent setup without closing the caller itself.
    frame, info, restore = FRAME

    def inspect(last, gap=0x90, alternative=None):
        target = B("4883ec28 4801d1 ff13 4883c428 c3")
        group = B("4889d9 4889fa")
        parts = [target]
        sites = []
        for n in range(2):
            addr = 0x1000 + sum((len(raw)+15) & ~15 for raw in parts)
            setup = frame+B("6690")+(alternative if alternative is not None and n else group)
            sites.append(addr+len(setup))
            end = restore if not n else B(last)
            parts.append(setup+direct(0xe8, sites[-1], 0x1000)+end)
        parts.append(B("31c0 c3"))
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        start = entries[2]+len(parts[2])
        assert start < entries[3]
        data[start-0xe00:entries[3]-0xe00] = bytes([gap])*(entries[3]-start)
        append_unwind(data, ["01040100 04420000", info, info, "01000000"])
        path.write_bytes(data)
        qs = [f"explain call:rva:{pc:x} 1" for pc in sites]
        queries = qs+[f"function-asm {entries[2]:x} 16"]+qs[::-1]
        a, b, _, d, e = [text(r) for r in run(exe, path, queries, mode="--session-compact")]
        assert a == e and b == d
        return a, b

    for last in ("90", "6690", "cc"):
        for row in inspect(last):
            assert "sub_1000(" in row and "rbx" in row and "rdi" in row, row
    for last, gap in (("90", 0xcc), ("cc90", 0x90), ("cd03", 0x90), ("ff10", 0x90)):
        assert all("sub_1000(" not in row for row in inspect(last, gap)), last
    for last in ("90", "cc"):
        assert "sub_1000(" not in inspect(last, alternative=B("4889d9"))[0]
        assert "sub_1000(" not in inspect(last, alternative=B("4889d9 4889fa 4989e8"))[0]


def shared_reader(exe, path):
    # Both arms call the same leaf through different relays. On the
    # second arm an additional source can arrive in RCX. The first
    # consumer in the leaf can be far beyond a nested local prefix.
    info = "01040100 04420000"
    head, tail = B("4883ec28"), B("4883c428 c3")

    def bridge(at, prep):
        setup = head+B(prep)
        return (setup+direct(0xe8, at+len(setup), 0x1060)+tail).ljust(32, b"\x90")

    def inspect(ins, pad, left="", right="", zero=True):
        begin = head+B("833900 7407")
        first = begin+direct(0xe8, 0x1000+len(begin), 0x1020)+B("eb05")
        first += direct(0xe8, 0x1000+len(first), 0x1040)+tail
        leaf = b"\x90"*pad+(B("0f57c0") if zero else b"")+B(ins)+b"\xc3"
        parts = [(first, info), (bridge(0x1020, left), info), (bridge(0x1040, right), info),
                 (leaf, "01000000")]
        return chain_view(exe, path, parts, [B("4889d9")])[0]

    one = "sub_1000(rbx)"
    two = "sub_1000(rbx,entry.rdx)"
    for pad in (0, 790):
        assert inspect("31c0", pad) == one
        assert inspect("8b02", pad) == two
        assert inspect("89d0 01f8", pad) == "sub_1000(rbx,entry.edx)"
        assert inspect("0fb6c2", pad) == "sub_1000(rbx,entry.dl)"
        assert inspect("418b00 0302", pad) == "sub_1000(rbx,entry.rdx,entry.r8)"
        assert inspect("8b01", pad, right="4889d1") == two
        assert inspect("8b01", pad, left="4889d1") == two
        assert inspect("8b01", pad, right="4889d1 4889f9") == one
        # A third read with no second observation is not a
        # contiguous call, even if the current caller just set RCX.
        assert "sub_1000(" not in inspect("418b00", pad)
    # No scalar return is defined. Keep the observed RDX as
    # physical evidence even when an XMM return remains open.
    open_call = inspect("8b02", 790, zero=False)
    assert "rdx=entry.rdx" in open_call, open_call


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        for case in (shifted_constructor, scalar_join, late_slot, carried, terminal_peer, shared_reader):
            case(sys.argv[1], Path(scratch)/(case.__name__+".dll"))
