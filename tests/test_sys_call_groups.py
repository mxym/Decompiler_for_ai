"""Win64 call recovery must not depend on caller size or cache warmth."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import append_unwind, direct
from test_native_callsite import run, text
from test_native_query import program
from test_native_stack_calls import B, FRAME
from test_sys_core_abi import chain_view


def long_caller(count, target, incoming, alt=None, extra=1):
    frame, info, restore = FRAME
    parts = [B(target)]
    uses = []
    addresses = []
    for n in range(extra+1):
        addr = 0x1000+sum((len(raw)+15) & ~15 for raw in parts)
        calls = []
        body = frame
        for i in range(count if not n else 1):
            writes = alt if alt is not None and not n and i==count-1 else incoming
            body += B(writes)
            calls.append(addr+len(body))
            body += direct(0xe8, calls[-1], 0x1000)
        parts.append(body+restore)
        uses.append(calls)
        addresses.append(addr)
    data, entries = program(parts)
    assert addresses == entries[1:]
    struct.pack_into("<I", data, 0x98+16, addresses[0])
    append_unwind(data, ["01040100 04420000"] + [info]*(len(parts)-1))
    return data, addresses[0], uses[0]


def repeated_sites(exe, path):
    # The callee directly consumes both registers but forwards to an
    # unknown helper. Two physical owners can establish the setup.
    # Many sites in one owner are not that corroboration.
    setup = "4889d9 4889fa"

    def check(n, padding=0, alt=None, extra=1):
        callee = "4883ec28 4801d1 " + "90 "*padding + "ff13 4883c428 c3"
        data, entry, sites = long_caller(n, callee, setup, alt, extra)
        path.write_bytes(data)
        full = f"explain {entry:x} 4096"
        first, last = (f"explain call:{ip:x} 1" for ip in (sites[0], sites[-1]))
        rows = run(exe, path, [last, full, first, full, last], mode="--session-compact")
        a, b, c, d, e = map(text, rows)
        assert a == e and b == d, (n, alt)
        count = b.count("sub_1000(")
        assert count == (n - int(alt is not None) if extra else 0), (n, padding, alt, count)
        assert ("sub_1000(" in c) == bool(extra), c
        assert ("sub_1000(" in a) == bool(extra and not alt), a

    check(95)
    check(95, extra=0)
    check(210, padding=1200)
    for missing in ("4889d9", setup+" 41b801000000", setup+" c644242007", "4889d9 6689fa"):
        check(95, alt=missing)


def retained_positions(exe, path):
    # The callee reads RCX and RDX itself. A tail on a separate path
    # takes the address of a register home, not of a stack parameter.
    info = "01040100 04620000"
    a = B("4883ec38 4889d0 4801c8 7405 4883c438 c3 4883c438")
    a += direct(0xe9, 0x1000+len(a), 0x1020)
    via = B("4883ec38 4531c0 4c894c2458 4c8d4c2450 4c894c2428")
    via += direct(0xe8, 0x1020+len(via), 0x1040) + B("4883c438 c3")
    parts = [(a, info), (via, info), (B("31c0 c3"), "01000000")]
    peers = B("4889d9 4889fa")
    cases = [
        ("", True),                         # both incoming positions
        ("4889d9", True),                   # unchanged RDX
        ("4889d9 85c0 7401 90", True),      # still original after join
        ("4889d9 6689fa", False),           # partial setter
        ("4889d9 4887d1", False),           # XCHG cannot freshen RCX
        ("4887d1", False),
        ("4889d9 4189c0", False),           # competing next position
        ("4889d9 c644242001", False),       # stack write
        ("4889d9 ff13", False),             # opaque intermediate call
        ("4889d9 85c0 7402 89fa", False),   # changed on just one arm
    ]
    for copies in (0, 1, 2):
        setups = [peers]*copies + [B(code) for code, _ in cases]
        rows = chain_view(exe, path, parts, setups)[copies:]
        for (code, valid), row in zip(cases, rows, strict=True):
            assert ("sub_1000(" in row) == (copies == 2 and valid), (copies, code, row)
        if copies == 2:
            assert "entry.rcx,entry.rdx" in rows[0] and "rbx,entry.rdx" in rows[1], rows


def recursive_caller(exe, path):
    # A normal exit exists independently of recursion. Each self call
    # sets a verified three-register bank after a separate helper.
    info = "01040100 04620000"
    reset = B("4883c438")
    start = B("4883ec38 4889d0 4589c1 4801c8 7405") + reset + B("c3")
    start += B("90")*512+B("48894c2428 4489442430 4585c9")
    pc = 0x1000+len(start)+2
    group = B("4889c2 448b442430 488b4c2428")
    leaf = (pc+5+len(group)+5+len(reset)+5+15) & ~15
    block = direct(0xe8, pc, leaf)+group+direct(0xe8, pc+5+len(group), 0x1000)
    top = start+bytes([0x74, len(block)])+block+reset
    top += direct(0xe9, 0x1000+len(top), leaf+16)
    tail = B("4883ec38 4c89442450 4c894c2458 4c8d4c2450 4c894c2428")
    tail += direct(0xe8, leaf+16+len(tail), leaf)+reset+B("c3")
    parts = [(top, info), (B("31c0 c3"), "01000000"), (tail, info)]
    setup = B("4889d9 4889fa 41b803000000")
    # Expose a local to a helper. The pointer in RAX can now alias
    # caller memory. Stack facts remain invalid in all cases.
    expose = B("488d4c2438 ff13")
    cases = [
        ("8340fc01", True),
        ("482110", True),
        ("488b4b08 4989c9 498b11", True),
        ("4c8b4b08", False),
        ("8344842001", False),
        ("4889c5 c6453001", True),
        ("c6453001", False),
        ("4889c5 4887442420", False),
        ("4889c5 48870424", True),   # exchange within the home area
        ("488700", False),
        ("48875018", False),
        ("4889c5 44880408", False),
        ("4889c5 85db 7405 c644242001", False),
        ("89442420", False),
    ]
    for op, valid in cases:
        # Contradictory setter cases must not affect later probes.
        args = [setup, setup, expose+B(op)+setup]
        row = chain_view(exe, path, parts, args)[-1]
        assert ("sub_1000(" in row) == valid, (op, row)



def pointer_corroboration(exe, path):
    # A separately witnessed pointer can survive unchanged in RCX.
    # Require its read on every arm plus a distinct complete setup,
    # exact widths and consumption of both positions at the callee.
    parts = [(B("4883ec28 488b01 480302 ff13 4883c428 c3"), "01040100 04420000")]
    prepared = B("4889d9 4889fa")
    second = B("488d542430")
    cases = [
        ("8b4110", True),
        ("8b4110 85db 7401 90", True),
        ("85db 7405 8b4110 eb03 8b4114", True),
        ("", False),
        ("488d4110", False),                   # computing the address
        ("4889cb", False),                     # copying the pointer
        ("85db 7403 8b4110", False),           # one arm lacks a read
        ("8b4110 4189c0", False),              # extra argument
        ("8b4110 6689f9", False),              # partial overwrite
        ("8b4110 4887d1", False),
        ("8b4110 ff13", False),                # reset
    ]
    for code, valid in cases:
        rows = chain_view(exe, path, parts, [prepared, B(code)+second])
        assert all(("sub_1000(" in r) == valid for r in rows), (code, rows)
    # Two copies of the weaker witness never become a complete bank.
    passed = B("8b4110")+second
    assert all("sub_1000(" not in r for r in chain_view(exe, path, parts, [passed, passed]))


def relay(img, path, op, tailstore="4531c0"):
    info = "01050100 04620000"
    restore = B("4883c438")
    start = B("4883ec38 4889d0 4801c8 740d 4531c9")
    start += direct(0xe8, 0x1000+len(start), 0x1060)+restore+B("c3")+restore
    start += direct(0xe9, 0x1000+len(start), 0x1030)
    via = B("4883ec38 "+tailstore+" 4c894c2458 4c8d4c2450 4c894c2428")
    via += B("90 90")
    via += direct(0xe8, 0x1030+len(via), 0x1070)+restore+B("c3")
    leaf = B("4883ec38 "+op+" 4883c438 c3")
    dest = 0x1060 + ((len(leaf)+15) & ~15)
    assert 0x1070==dest and len(start)<=48 and len(via)<=48
    parts = [(start, info), (via,info), (leaf,info), (B("31c0 c3"), "01000000")]
    fresh = B("4889d9 4889fa")
    tests = [fresh, fresh, B("4889d9")]
    return chain_view(img, path, parts, tests)[-1]


def separate_tails(exe, path):
    # One branch forwards a still untouched R8 into a direct
    # helper. The other exposes just its own home area. Keep the
    # explicit second argument only with a closed proof on both.
    for op in ("31c0", "488b02"):
        assert "sub_1000(rbx,entry.rdx)" in relay(exe, path, op)
    # An opaque transfer, real consumption, or publishing the
    # original R8 home in a vararg list reopens the third position.
    for op in ("4489c0", "ff13", "4c89442450"):
        assert "sub_1000(rbx,entry.rdx)" not in relay(exe, path, op)
    assert "sub_1000(rbx,entry.rdx)" not in relay(exe, path, "31c0", "4c89442450")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        sample = Path(td) / "peers.dll"
        repeated_sites(sys.argv[1], sample)
        retained_positions(sys.argv[1], sample)
        recursive_caller(sys.argv[1], sample)
        pointer_corroboration(sys.argv[1], sample)
        separate_tails(sys.argv[1], sample)
