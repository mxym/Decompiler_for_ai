"""Static PE64 and ELF exception effects, imported contracts and local branch joins."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_callsite import run, text
from test_native_elf_exits import closed_frames
from test_native_query import image, program
from cli_views import session_row


def branch(opcode, site, target):
    return bytes([opcode]) + struct.pack("<i", target - site - 5)


def fixture(body, *, name="_CxxThrowException", dll="VCRUNTIME140.dll",
            frame="01 04 01 00 04 42 00 00", parent=None, outer_frame=None, delayed=False):
    # The first call enters a local wrapper. Only a normal return can
    # reach the second call. A separate import thunk lives at 10d0.
    data = image()
    struct.pack_into("<I", data, 0x98+240+40+8, 0x200)
    data[0x200:0x300] = b"\xcc"*256
    data[0x200:0x20b] = branch(0xe8, 0x1000, 0x1020 if parent else 0x1040) + branch(0xe8, 0x1005, 0x10e0) + b"\xc3"
    data[0x240:0x240+len(body)] = body
    data[0x2d0:0x2d6] = bytes.fromhex("ff 25 aa 0f 00 00")
    data[0x2e0] = 0xc3
    if delayed:
        struct.pack_into("<II", data, 0x98+112+13*8, 0x2000, 64)
        struct.pack_into("<8I", data, 0x400, 1, 0x20d0, 0, 0x2080, 0x2060, 0, 0, 0)
    else:
        struct.pack_into("<II", data, 0x98+120, 0x2000, 40)
        struct.pack_into("<5I", data, 0x400, 0x2060, 0, 0, 0x20d0, 0x2080)
    struct.pack_into("<Q", data, 0x460, 0x2090)
    struct.pack_into("<Q", data, 0x480, 0x2090)
    for off, label in ((0x4d0, dll), (0x492, name)):
        data[off:off+len(label)+1] = label.encode()+b"\0"
    rows = [(0x1000, 0x100b, 0)]
    if parent:
        data[0x220:0x220+len(parent)] = parent
        rows.append((0x1020, 0x1020+len(parent), 0x21c0))
        record = bytes.fromhex(outer_frame or "01 04 01 00 04 42 00 00")
        data[0x5c0:0x5c0+len(record)] = record
    rows.append((0x1040, 0x1040+len(body), 0x2180 if frame else 0))
    record = bytes.fromhex(frame)
    data[0x580:0x580+len(record)] = record
    struct.pack_into("<II", data, 0x98+136, 0x2100, 12*len(rows))
    for index, row in enumerate(rows):
        struct.pack_into("<III", data, 0x500+index*12, *row)
    return data


def breakpoints(exe, path):
    # Unknown interrupt handling remains visible even when the only
    # in-body continuation is another decoded block.
    cases = {
        "byte": "80 39 00 74 01 cc b8 03 00 00 00 c3",
        "carry": "85 c9 75 01 cc 11 d0 c3",
        "observe": "85 c9 74 01 cc 9c 58 c3",
        "two": "80 39 00 74 01 cc 80 3a 00 75 01 cc 31 c0 c3",
        "gap": "85 d2 74 02 cc 90 31 c0 c3",
        "vector": "85 c9 74 02 cd 03 31 c0 c3",
        "shared": "85 c0 74 06 80 39 00 74 01 cc 31 c0 c3",
        "incoming": "85 c0 74 05 80 39 00 74 01 cc 31 c0 c3",
        "reuse": "85 c9 74 01 cc 75 01 cc 31 c0 c3",
    }
    contents, addresses = program([bytes.fromhex(code) for code in cases.values()])
    path.write_bytes(contents)
    commands = [session_row(verb, f"{pc:x}") for pc in addresses for verb in ("explain", "explain detail=full", "asm func:")]
    replies = run(exe, path, commands)
    assert all("interrupt transfer" in r["scope"] for r in replies), replies
    s = dict(zip(cases, map(text, replies[::3])))
    assert s["byte"].splitlines() == ["if (mem8[rcx]) int3", "eax=3", "ret"], s
    assert "flags = cmp8" in text(replies[1]) and "int3" in text(replies[1])
    assert "jz " in text(replies[2]) and "int3" in text(replies[2])
    assert "test ecx" in s["carry"] and "adc eax" in s["carry"]
    assert "test ecx" in s["observe"] and "pushfq" in s["observe"]
    assert s["two"].startswith("if (mem8[rcx]) int3\nif (!mem8[rdx]) int3\n")
    for name in ("gap", "vector", "incoming"):
        assert "jz " in s[name], s[name]
    assert s["shared"].splitlines() == ["if (eax) {", " if (mem8[rcx]) int3", "}", "eax=0", "ret"], s["shared"]
    assert "test ecx" in s["reuse"] and s["reuse"].count("int3") == 2
    first, second = run(exe, path, ["explain entry 1", "explain entry 2 1"])
    assert first["limited"] and text(first)+"\n"+text(second) == s["byte"]
    assert first["lines"][0]["rva"] == addresses[0]
    commented = run(exe, path, ["explain entry"], "1005 ; sample annotation\n")[0]
    assert "sample annotation" in text(commented) and "int3" in text(commented), commented


def detached_exits(exe, root):
    def inspect(label, setup="", fall="31 c0 c3", *, indirect=False, symbol=True, delayed=False):
        # The branch lands after another independent routine's RET, in
        # the middle of a runtime row. Reading from its start is wrong.
        prefix = bytes.fromhex(setup)
        site = 0x1044+len(prefix)
        call = b"\xff\x15"+struct.pack("<i", 0x2080-site-6) if indirect else branch(0xe8, site, 0x10d0)
        data = fixture(bytes.fromhex("c3 90 90 90")+prefix+call, dll="libstdc++-6.dll" if symbol else "tools.dll",
                       name="_ZSt20__throw_length_errorPKc", delayed=delayed)
        data[0x200:0x20b] = bytes.fromhex("85 c9 0f 85 3c 00 00 00 "+fall)
        path = root/(label+".exe")
        path.write_bytes(data)
        brief, raw, full, repeat, tail = run(exe, path, [
            "explain entry", "asm func:entry", "explain detail=full entry", "explain entry", "explain entry 1 1"])
        assert brief == repeat and "jnz +0x1044" in text(raw) and "throw" not in text(raw), (brief, raw)
        assert "1044" in text(full) and "1044" in text(brief)
        assert tail["lines"][0]["text"] == text(brief).splitlines()[1]
        return text(brief)

    # A plain import can be reached by a thunk or a direct IAT call.
    for i, setup in enumerate(("", "48 8d 0d 35 10 00 00", "48 89 d1 41 89 c0", "31 c9")):
        s = inspect(f"target-{i}", setup, indirect=i % 2 != 0)
        assert s.startswith("if (ecx) __throw_length_error via +0x1044\n"), s
    for i, setup in enumerate(("11 d0", "74 00", "ff d0", "48 8b 01", "9f", "89 11", "90 "*8)):
        assert "throw" not in inspect(f"target-open-{i}", setup)
    assert "throw" not in inspect("wrong-runtime", symbol=False)
    assert "throw" not in inspect("lazy-runtime", delayed=True)
    # Supplying a known exit on one edge cannot hide flags on the other.
    s = inspect("target-carry", fall="11 d0 c3")
    assert "test ecx" in s and "adc eax" in s, s

    # A detached throw still needs a valid Win64 call frame. Its setup
    # can also use an address derived from RSP even though the import
    # itself is known and does not return normally.
    def frame_view(setup, info="01 05 02 00 05 32 01 30", change="", project=""):
        pre = bytes.fromhex(setup)
        data = fixture(bytes.fromhex("c3 90 90 90") + pre + branch(0xe8, 0x1044+len(pre), 0x10d0),
                       dll="libstdc++-6.dll", name="_ZSt20__throw_length_errorPKc")
        start = bytes.fromhex("53 48 83 ec 20 " + change + "85 c9 0f 85")
        body = start + struct.pack("<i", 0x44-len(start)-4) + bytes.fromhex("89 d0 48 83 c4 20 5b c3")
        data[0x200:0x200+len(body)] = body
        struct.pack_into("<III", data, 0x500, 0x1000, 0x1000+len(body), 0x21c0)
        record = bytes.fromhex(info)
        data[0x5c0:0x5c0+len(record)] = record
        path = root/"frame-exit.exe"
        path.write_bytes(data)
        brief, raw, full, repeat = run(exe, path, [
            "explain entry", "asm func:entry", "explain detail=full entry", "explain entry"], project)
        assert brief == repeat and "jnz +0x1044" in text(raw)
        assert "push rbx" in text(raw) and "pop rbx" in text(raw)
        assert "push(rbx)" in text(full) and "pop(rbx)" in text(full)
        return text(brief)

    for setup in ("", "48 89 d1", "48 8d 0d 35 10 00 00", "31 c9"):
        s = frame_view(setup)
        assert "__throw_length_error via +0x1044" in s and "rsp" not in s and "push" not in s, s
    for setup in ("48 89 e1", "89 e1", "48 8d 4c 24 20", "67 8d 4c 24 20", "48 89 e0 48 8d 48 10"):
        s = frame_view(setup)
        assert "__throw_length_error via +0x1044" in s and "push" in s and "pop" in s, s
    for s in (frame_view("", ""), frame_view("", "01 05 02 00 05 42 01 30"),
              frame_view("", "09 05 02 00 05 32 01 30"), frame_view("", change="48 89 e2 "),
              frame_view("11 d0"), frame_view("", project="1000 ; keep original save\n")):
        assert "push" in s and "pop" in s, s

    # A versioned ELF import uses its own contract, even when a symbol
    # from a different library has the same visible label.
    for indirect, call in ((True, "ff 15 b7 22 00 00"), (False, "e8 28 00 00 00")):
        for library, matches in (("libstdc++.so.6", True), ("tools.so", False)):
            data = closed_frames("48 89 f7 "+call, caller="85 ff 75 1c 31 c0 c3",
                                 imports={"name": "_ZSt20__throw_length_errorPKc", "version": "GLIBCXX_3.4",
                                          "soname": library, "indirect": indirect})
            path = root/f"detached-{library}-{indirect}.so"
            path.write_bytes(data)
            brief, raw = run(exe, path, ["explain 1000", "asm func:1000"])
            assert ("if (edi) got:__throw_length_error via +0x1020" in text(brief)) == matches, brief
            assert "jnz +0x1020" in text(raw) and "throw" not in text(raw), raw


def forwarding_flags(exe, path):
    # A caller's test survives a forwarded call if *any* reachable
    # observer may read it, including the continuation after a near RET.
    cases = [
        ("48 8b 09", "83 c0 02 c3", True),
        ("48 8b 09", "11 d0 c3", False),
        ("11 d0", "83 c0 02 c3", False),
        ("89 c9", "d3 e0 11 d0 c3", False),
        ("89 c9", "85 c9 9f c3", False),
        ("89 c9", "85 c9 c3", True),
        ("89 c9", "cc 85 c9 c3", False),
        ("89 c9", "ff e0", False),
        ("89 c9", "eb fe", False),
    ]
    bodies = []
    for move in ("", "89 c9"):
        for prefix, final, _ in cases:
            pc = 0x1000+16*len(bodies)
            guard = bytes.fromhex("89 11 85 d2 "+move+" 74 05")
            forward = bytes.fromhex(prefix)
            bodies.extend([guard + branch(0xe8, pc+len(guard), pc+16) + b"\xc3",
                           forward + branch(0xe9, pc+16+len(forward), pc+32), bytes.fromhex(final)])
    data, pcs = program(bodies)
    path.write_bytes(data)
    commands = [session_row(q, f"{ip:x}") for ip in pcs[::3] for q in ("explain", "asm func:")]
    answers = run(exe, path, commands)
    for i, (_, _, merged) in enumerate(cases*2):
        brief, raw = answers[2*i:2*i+2]
        assert ("test edx" not in text(brief)) == merged and "if (edx)" in text(brief), brief
        assert "test edx" in text(raw) and "call +" in text(raw), raw


def check(exe, root):
    forwarding_flags(exe, root/"forwarded.exe")
    detached_exits(exe, root)
    breakpoints(exe, root/"breakpoints.exe")

    def verify(label, data, stop):
        path = root/(label+".exe")
        path.write_bytes(data)
        calls, raw, brief, refs, again = run(exe, path, [
            "calls entry", "asm func:entry", "explain entry", "xref 10e0", "calls entry"])
        assert len(calls["lines"]) == (1 if stop else 2) and calls == again, (label, calls, again)
        assert ("noreturn" in text(raw)) == stop and (len(raw["lines"]) == 1) == stop, (label, raw)
        assert ("10e0" not in text(brief)) == stop, (label, brief)
        assert (not any(row["rva"] == 0x1005 for row in refs["lines"])) == stop, (label, refs)

    def wrapper(prefix="", tail="cc", indirect=False):
        code = bytes.fromhex("48 83 ec 28 "+prefix)
        site = 0x1040 + len(code)
        call = b"\xff\x15"+struct.pack("<i", 0x2080-site-6) if indirect else branch(0xe8, site, 0x10d0)
        return code + call + bytes.fromhex(tail)

    for issue in ("", "writable", "returning", "not-start", "missing-frame"):
        code = b"\xc3" if issue == "returning" else wrapper()
        data = fixture(code, frame="" if issue == "missing-frame" else "01 04 01 00 04 42 00 00")
        data[0x200:0x205] = branch(0xe8, 0x1000, 0x1095)
        for pc in (0x1090, 0x1095, 0x109a):
            dst = (0x1041 if issue == "not-start" else 0x1040) if pc == 0x1095 else 0x10e0
            data[pc-0xe00:pc-0xe00+5] = branch(0xe9, pc, dst)
        if issue == "writable":
            struct.pack_into("<I", data, 0x98+240+36, 0xe0000020)
        verify("incremental-"+issue, data, not issue)

    for indirect in (False, True):
        # Both paths must end at the throw. Even if INT3 resumes, the
        # following instruction is the call, never a return.
        for i, prefix in enumerate(("", "85 c9 74 01 90", "85 d2 75 01 cc")):
            code = wrapper(prefix, "48 8b 74 24 30 90", indirect)
            verify(f"merge-{i}-{indirect}", fixture(code), True)
        # The other arm or the resumed breakpoint can return.
        for i, prefix in enumerate(("85 c9 74 01 c3", "85 c9 74 02 cc c3", "85 c9 74 01 f4",
                                    "85 c9 74 02 cd 03", "85 c9 74 01 48 89 c1")):
            verify(f"open-{i}-{indirect}", fixture(wrapper(prefix, indirect=indirect)), False)
    leaf = wrapper()
    handler = "09 04 01 00 04 42 00 00 e0 10 00 00 00 00 00 00"
    for i, record in enumerate(("", handler, "21 04 01 00 04 42 00 00", "01 04 01 00 04 62 00 00",
                                "01 03 01 00 03 42 00 00", "01 03 01 00 04 42 00 00",
                                "01 04 01 00 04 01 00 00")):
        verify(f"frame-{i}", fixture(leaf, frame=record), False)
    parent = bytes.fromhex("48 83 ec 28") + branch(0xe8, 0x1024, 0x1040) + b"\xcc"
    for i, code in enumerate((leaf, wrapper("85 c9 74 01 cc"))):
        verify(f"chain-{i}", fixture(code, parent=parent), True)
        verify(f"caught-{i}", fixture(code, parent=parent, outer_frame=handler), False)
        verify(f"inner-catch-{i}", fixture(code, parent=parent, frame=handler), False)
    # A conditional wrapper ends in a CALL to a second verified
    # wrapper. The padding after the call conveys no return contract.
    for i, pad in enumerate(("", "90", "cc", "90 cc", "cc cc")):
        outer = bytes.fromhex("48 83 ec 28 85 c9 74 01 cc") + branch(0xe8, 0x1029, 0x1040) + bytes.fromhex(pad)
        verify(f"dispatch-throw-{i}", fixture(wrapper("85 c9 74 01 cc"), parent=outer), True)
        verify(f"dispatch-returns-{i}", fixture(wrapper("85 c9 74 01 c3"), parent=outer), False)
        verify(f"dispatch-catch-{i}", fixture(leaf, parent=outer, outer_frame=handler), False)
        verify(f"dispatch-handler-{i}", fixture(leaf, parent=outer, frame=handler), False)
        verify(f"dispatch-import-{i}", fixture(leaf, parent=outer, dll="model.dll"), False)

    verify("delay", fixture(leaf, delayed=True), False)
    verify("other", fixture(leaf, dll="model.dll"), False)
    for i, (dll, name, stop) in enumerate((
        ("msvcp140.dll", "?_Xbad_function_call@std@@YAXXZ", True),
        ("MSVCP140D.DLL", "?_Xlength_error@std@@YAXPEBD@Z", True),
        ("my-library.dll", "?_Xlength_error@std@@YAXPEBD@Z", False),
        ("msvcp140.dll", "?_Xlength_error@std@@YAXPEAD@Z", False),
        ("ucrtbase.dll", "_invalid_parameter_noinfo_noreturn", True),
        ("ucrtbase.dll", "_invalid_parameter_noinfo", False),
        ("api-ms-win-crt-runtime-l1-1-0.dll", "_invoke_watson", True),
        ("pricing.dll", "_invoke_watson", False),
        ("api-ms-win-crt-runtime-l1-1-0.dll", "terminate", True),
        ("UCRTBASED.DLL", "terminate", True),
        ("ucrtbase.dll", "set_terminate", False),
        ("pricing.dll", "terminate", False),
        ("api-ms-win-crt-runtime-l1-test.dll", "terminate", False),
        ("libc++.dll", "__cxa_throw", True),
        ("LIBC++ABI.DLL", "__cxa_rethrow", True),
        ("libunwind.dll", "_Unwind_Resume", True),
        ("libc++.dll", "_ZSt9terminatev", True),
        ("libstdc++-6.dll", "__cxa_call_terminate", True),
        ("libc++.dll", "_Unwind_Resume", False),
        ("libunwind.dll", "__cxa_throw", False),
        ("libc++.dll", "_ZSt20__throw_length_errorPKc", False),
        ("libunwind.dll", "_Unwind_resume", False),
        ("my-libc++.dll", "__cxa_throw", False),
    )):
        verify(f"qualified-{i}", fixture(leaf, dll=dll, name=name), stop)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] qualified exception exits and independent handler-free wrappers")
