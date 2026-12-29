"""Control flow, stack areas and independent SysV argument banks in stripped ELF."""

import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_call_inputs import direct
from test_native_elf_exits import invoice
from test_native_callsite import run, text
from test_sys_core_abi import B, framed_elf


SCALARS = "f20f58c1 c3"
SIX = "4889f8 4801f0 4801d0 4801c8 4c01c0 4c01c8 "
ARG7 = SIX+"4803442408 c3"
VECTOR = "sub_1080(xmm0.f64,xmm1.f64)"
STACK = "sub_1080(rdi,rsi,rdx,rcx,r8,r9,mem64[rsp])"


def diamond(left, right):
    a, b = B(left), B(right)
    return (B("85ff 74")+bytes([len(a)+2])+a+B("eb")+bytes([len(b)])+b).hex()


def probe(exe, file, setup, target, helpers=None, *, end="4883c408 c3", tail=False):
    caller = B(setup)
    site = 0x1000+len(caller)
    caller += direct(0xe9 if tail else 0xe8, site, 0x1080)+B("" if tail else end)
    entries = {0x1000: caller, 0x1080: B(target), **(helpers or {})}
    file.write_bytes(framed_elf(entries))
    main = "explain 1000 96"
    ask = [main, "function-asm 1000 96"]
    if not tail:
        ask += [f"explain call:0x{site:x} 1"]
    first, raw, *other = run(exe, file, ask+[main], mode="--session-compact")
    assert text(first) == text(other[-1]) and "sub_1080(" not in text(raw), (first, raw, other)
    if not tail:
        assert ("sub_1080(" in text(first)) == ("sub_1080(" in text(other[0])), (first, other)
    return text(first)


def imported(file, name, version="2.2.5", provider="libc.so.6", *, indirect=False,
             tail=False, prefix="", after="", **opts):
    data = invoice(name=name, soname=provider, version="GLIBC_"+version, indirect=indirect, **opts)
    body = B(("" if tail else "53 ")+prefix)
    ip = 0x1000+len(body)
    if indirect:
        body += B("ff25" if tail else "ff15")+struct.pack("<i", 0x32e0-ip-6)
    else:
        body += direct(0xe9 if tail else 0xe8, ip, 0x1050)
    if not tail:
        body += B(after+" 5b c3")
    data[0x200:0x200+len(body)] = body
    struct.pack_into("<Q", data, 0x518+16, len(body))
    file.write_bytes(data)
    return ip

def check_imports(exe, file):
    # The declaration pins both banks' positions, including leading SSE.
    # A declaration alone must never become a value proof.
    for indirect in (False, True):
        for name, options, args in [
                ("getpid", {}, ""), ("read", {}, "edi,rsi,rdx"),
                ("mmap", {}, "rdi,rsi,edx,ecx,r8d,r9"),
                ("memchr", {}, "rdi,esi,rdx"),
                ("__errno_location", {}, ""),
                ("pthread_mutex_lock", {}, "rdi"),
            ("__wctype_l", {}, "rdi,rsi"),
            ("__nl_langinfo_l", {}, "edi,rsi"),
            ("__memcpy_chk", dict(version="2.3.4"), "rdi,rsi,rdx,rcx"),
            ("__memset_chk", dict(version="2.3.4"), "rdi,esi,rdx,rcx"),
                ("pow", dict(provider="libm.so.6", version="2.29"), "xmm0.f64,xmm1.f64"),
                ("sincos", dict(provider="libm.so.6"), "xmm0.f64,rdi,rsi"),
                ("ldexpf", {}, "xmm0.f32,edi"),
                ("ldexpf", dict(provider="libm.so.6"), "xmm0.f32,edi"),
                ("free", dict(prefix="ffd3"), "rdi"),
                ("strlen", dict(prefix="ba2a000000 4889df"), "rdi"),
                ("getpid", dict(prefix="bf03000000"), "")]:
            ip = imported(file, name, indirect=indirect, **options)
            ask = f"explain call:0x{ip:x} 1"
            one, raw, all_rows, again = run(exe, file, [ask, "function-asm 1000 32", "explain 1000 32", ask],
                                            mode="--session-compact")
            target = "got:"+name if indirect else "sub_1050"
            assert target+"("+args+")" in text(all_rows), (name, indirect, all_rows)
            assert target+"(" not in text(raw) and text(one) == text(again), (raw, one, again)
            assert "got:"+name in text(one) and target+"(" in text(one), one
            if name == "free":
                assert "ABI" in text(one) and "entry." not in text(one), one
            if name == "strlen":
                assert "edx=42" in text(all_rows) and "rdi=rbx" in text(all_rows), all_rows
            if name == "getpid" and options:
                assert "edi=3" in text(all_rows), all_rows
        # Wrong provider, old or fabricated version, weak or duplicate
        # relocation and an open-ended parameter list all stay unbound.
        for name, options in [
                ("pow", dict(provider="libc.so.6", version="2.29")),
                ("pow", dict(provider="libm.so.6", version="2.30")),
                ("__memcpy_chk", dict(version="2.14")),
            ("__nl_langinfo_l", dict(version="2.3")), ("__strlen", {}),
            ("__sprintf_chk", dict(version="2.3.4")),
            ("strlen", dict(info=0x22)), ("strlen", dict(version_id=0x8002)),
                ("strlen", dict(defined=True)), ("strlen", dict(missing=True)),
                ("strlen", dict(flags=2)), ("printf", {}), ("open", {}), ("setjmp", {})]:
            imported(file, name, indirect=indirect, **options)
            row, = run(exe, file, ["explain 1000 32"], mode="--session-compact")
            assert "sub_1050(" not in text(row) and "got:"+name+"(" not in text(row), row
    imported(file, "strlen", duplicate=True)
    row, = run(exe, file, ["explain 1000 32"], mode="--session-compact")
    assert "sub_1050(" not in text(row), row


def focus_constants(exe, file):
    # Keep values across copies and agreeing joins, but neither partial
    # writes nor a call may borrow the old constant. The site itself is
    # always present, including before a warmed-up body.
    same = diamond("ba2a000000", "ba2a000000")
    other = diamond("ba2a000000", "ba2b000000")
    for setup, value, writers in [
            ("ba2a000000 89db", "rdx=42", [0x1001]),
            ("b82a000000 89c2 89db", "rdx=42", [0x1001, 0x1006]),
            ("ba2a000000 89db b209", None, []),
            ("ba2a000000 87d3 89db", None, []),
            ("ba2a000000 85ff 0f45d1 89db", None, []),
            ("ba2a000000 89db ffd3", None, []),
            (same+" 89db", "rdx=42", [0x1005, 0x100c]),
            (other+" 89db", None, []),
            (diamond("ba2a000000", "")+" 89db", None, []),
            ("ba2a000000 85ff 74 04 ffcb 75fc 89db", "rdx=42", [0x1001]),
            ("ba2a000000 85ff 74 06 ffc2 ffcb 75fa 89db", None, [])]:
        ip = imported(file, "memcpy", prefix=setup)
        one = f"explain call:0x{ip:x} 1"
        all_rows = "explain 0x1000 32"
        commands = [one, all_rows, one, "function-asm 0x1000 32", all_rows]
        result = subprocess.check_output(
            [exe, file, "--session-compact", "--gpu=off", "--source-map"],
            input=("\n".join(commands)+"\n").encode(), timeout=30)
        cold, body, warm, raw, again = map(json.loads, result.splitlines())
        assert "got:memcpy" in text(cold) and text(cold) == text(warm), (setup, cold, warm)
        assert body["lines"] == again["lines"] and "sub_1050(" not in text(raw)
        assert cold["lines"] == warm["lines"] and "rdx=42" not in text(body)
        sources = cold["lines"][0]["src"][0]
        assert ip in sources, cold
        if value:
            assert value in text(cold) and sources == writers+[ip], (setup, cold)
        else:
            assert "rdx=42" not in text(cold), (setup, cold)
    # Argument positions five and six are GPRs, not Win64 stack slots.
    ip = imported(file, "mmap", prefix="41b908000000 89db")
    row, = run(exe, file, [f"explain call:0x{ip:x} 1"], mode="--session-compact")
    assert "r9=8" in text(row) and "rsp+" not in text(row), row


def positions(exe, file):
    # Only an independently placed assignment dead on every successor
    # can lose its register name. Keep narrower writes, the full load
    # width, and a setter observed on even one outgoing arm.
    for indirect in (False, True):
        target = "got:strlen" if indirect else "sub_1050"
        for mov, after, args in [
            ("4889df", "", "rbx"), ("488d7b20", "", "rbx+32"),
            ("488b3b", "", "mem64[rbx]"), ("bf2d000000", "", "rdi"),
            ("4889df", "4889f8", "rdi=rbx"),
            ("4889df", "85c0 7403 4889f8", "rdi=rbx"),
            ("4889df", "85c0 7403 4889c7", "rbx")]:
            pc = imported(file, "strlen", indirect=indirect, prefix=mov, after=after)
            ask = f"explain call:{pc:#x} 1"
            requests = [ask, "function-asm 1000 32", "explain 1000 48", ask]
            result = subprocess.check_output(
                [exe, file, "--session-compact", "--source-map", "--gpu=off"],
                input=("\n".join(requests)+"\n").encode(), timeout=30)
            one, raw, page, again = map(json.loads, result.splitlines())
            assert one["lines"] == again["lines"], (one, again)
            for view in (one, page):
                assert target+"("+args+")" in text(view), (mov, after, view)
                if mov == "bf2d000000":
                    assert "edi=45" in text(view), view
            assert one["lines"][0]["src"] == [[0x1001, pc]], one
            assert target+"(" not in text(raw), raw


def scalar_arguments(exe, file):
    # EDI is a full zero-extended size, but the same write in front
    # of a pointer contract must be left as an address computation.
    for indirect in (False, True):
        for name, setup, args, writers in (
                ("malloc", "bf2d000000", "45", [0x1001]),
                ("malloc", "bfffffffff", "0xffffffff", [0x1001]),
                ("calloc", "be18000000 bf01000000", "1,24", [0x1001, 0x1006]),
                ("calloc", "bf09000000 be02000000", "9,2", [0x1001, 0x1006]),
                ("malloc", "ffd3 bf06000000", "6", [0x1003]),
                ("malloc", "bf30000000 48890c24", "48", [0x1001, 0x1006]),
                ("calloc", "bf04000000 48890c24 be13000000", "4,19", [0x1001, 0x1006, 0x100a])):
            pc = imported(file, name, prefix=setup, indirect=indirect)
            target = "got:"+name if indirect else "sub_1050"
            commands = [f"explain call:{pc:x} 1", "explain 1000 32", "function-asm 1000 32"]
            result = subprocess.check_output([exe, file, "--session-compact", "--source-map", "--gpu=off"],
                                             input=("\n".join(commands+commands[::-1])+"\n").encode(), timeout=30)
            answers = list(map(json.loads, result.splitlines()))
            assert [a["lines"] for a in answers[:3]] == [a["lines"] for a in answers[:2:-1]]
            assert target+"(" not in text(answers[2])
            store = "48890c24" in setup
            for focused, page in zip((True, False), answers[:2]):
                call = next(x for x in page["lines"] if target+"(" in x["text"])
                # An indirect call has a separate store row. A focused
                # result references its setter and does not pull in a
                # non-argument spill. A grouped store stays in order.
                split = store and indirect
                expected = "rdi="+args if split and focused else args
                assert target+"("+expected+")" in call["text"], (setup, call)
                required = set(writers+[pc])
                if split and focused:
                    required.remove(0x1006)
                assert required <= {v for g in call["src"] for v in g}, (setup, call)
                if store and not (split and focused):
                    assert text(page).index("[rsp]=rcx") < text(page).index(target+"(")
        for setup, after in (
                ("bf2d000000", "4889f8"), ("bf2d000000", "85c0 7403 4889f8"),
                ("bf2d000000 40b709", ""), ("bf2d000000 ffd3", ""),
                (diamond("bf2d000000","bf2e000000"), "")):
            pc = imported(file, "malloc", indirect=indirect, prefix=setup, after=after)
            one, body = run(exe, file, [f"explain call:{pc:x} 1", "explain 1000 32"], mode="--session-compact")
            target = "got:malloc" if indirect else "sub_1050"
            for page in (one, body):
                assert target+"(45)" not in text(page), (setup, after, page)
                if after:
                    assert "edi=45" in text(page), page

        # A spill that uses the setter blocks its deletion. The value
        # at a later call is still known. Keep the write in the body
        # and the physical register in the one-row result.
        for store, expr in (("48893c24", "[rsp]=rdi"), ("48890c3c", "[rsp+45]=rcx")):
            pc = imported(file, "malloc", indirect=indirect, prefix="bf2d000000 "+store)
            one, body = run(exe, file, [f"explain call:{pc:x} 1", "explain 1000 32"], mode="--session-compact")
            assert target+"(rdi=45)" in text(one), one
            listing = text(body)
            assert listing.index("edi=45") < listing.index(expr) < listing.index(target+"(45)"), listing


def check(exe, file):
    scalar_arguments(exe, file)
    positions(exe, file)
    focus_constants(exe, file)
    check_imports(exe, file)
    frame = "4883ec08 "
    xmm = diamond("0f28c2", "0f28c3")
    assert VECTOR in probe(exe, file, frame+xmm, SCALARS)
    assert "tail "+VECTOR in probe(exe, file, xmm, SCALARS, tail=True)
    # Register sources may differ, provided every predecessor supplies
    # the same argument locations. Optional extras stay visible.
    assert VECTOR in probe(exe, file, frame+diamond("0f28c2", ""), SCALARS)
    assert VECTOR not in probe(exe, file, frame+diamond("0f28d3", ""), SCALARS)
    assert STACK in probe(exe, file, diamond("6a02", "6a03"), ARG7)
    qword = "48c7042407000000"
    dword = "c7042409000000"
    for a, b, ok in [(qword, qword, True), (qword, "48891c24", True), (qword, dword, False),
                     (qword, "", False), ("", qword, False), ("6a07", qword, False),
                     (qword, qword+" c644240300", False), (qword, qword+" 48891b", False)]:
        row = probe(exe, file, frame+diamond(a, b), ARG7)
        assert ("sub_1080(" in row) == ok, (a, b, row)
    # Optimized callers regularly turn their saved RBP into a GPR.
    # An RSP-relative outgoing slot survives. A store through an unknown
    # RBP, or restoring RSP from it, cannot preserve the same evidence.
    for write in ("4889fd", "89f5", "488d6f08", "31ed", "480f45ef"):
        pre = "55 4889e5 4883ec10 "+qword+" "+write+" "
        for suffix, ok in [("", True), ("48895df0", False), ("4889ec", False),
                           ("4889dd 48895df8", False), ("48891c24", True)]:
            row = probe(exe, file, pre+suffix, ARG7, end="4883c410 5d c3")
            assert (STACK in row) == ok, (write, suffix, row)
        assert VECTOR in probe(exe, file, "55 "+write, SCALARS, end="5d c3")

    # A loop that does not modify the submitted slot keeps the proof.
    # A single narrow write on the back edge invalidates the initial store.
    for op, ok in (("ffc6", True), ("c644240301", False)):
        body = B(op+" ffcb")
        loop = (B("85db 74")+bytes([len(body)+2])+body+B("75")+bytes([254-len(body)])).hex()
        row = probe(exe, file, frame+qword+loop, ARG7)
        assert ("sub_1080(" in row) == ok, row
    assert VECTOR in probe(exe, file, frame+"83fb01 7e05 ffcb 75fc 90", SCALARS)

    # A helper can preserve all outer entry inputs, but a helper
    # reading its own stack must never donate its arguments to its parent.
    wrap = frame+direct(0xe8, 0x1084, 0x10c0).hex()+" 4883c408 "
    assert STACK in probe(exe, file, "6a01", wrap+ARG7, {0x10c0: B("c3")})
    assert STACK not in probe(exe, file, "6a01", wrap+"c3", {0x10c0: B(ARG7)})
    assert STACK not in probe(exe, file, "6a01", wrap+"c3", {
        0x10c0: direct(0xe9, 0x10c0, 0x1100), 0x1100: B(ARG7)})
    # A real tail keeps the caller's stack reference.
    assert STACK in probe(exe, file, "6a01", direct(0xe9, 0x1080, 0x10c0).hex(), {0x10c0: B(ARG7)})

    # Both arms must establish the same AL before the variadic branch.
    va = ("55 4889e5 4883ec30 488975d8 84c07408 0f2945e0 0f294df0 "
          "89f8 480345d8 660fefc0 f20f5845e0 f20f5845f0 c9 c3")
    for left, right, ok in (("b002", "b802000000", True), ("b002", "b001", False),
                            ("b002", "", False), ("", "b002", False)):
        row = probe(exe, file, frame+diamond(left, right), va)
        assert ("SysV saves, al=2" in row) == ok, (left, right, row)
        assert ("sub_1080(" in row) == ok, (left, right, row)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"calls.so")
