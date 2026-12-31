"""Proven ordinary imports with and without a verified continuation."""
from pathlib import Path
import json
import os
import struct
import subprocess
import sys
import tempfile

from test_native_call_inputs import add_crt_import, append_unwind, direct
from test_native_callsite import run, text
from test_native_query import program


def make(kind=""):
    prologue = "48 83 ec 28"
    # Define arg3 first. Both LEAs are independent of register order.
    number = "41 b8 15 00 00 00"
    rhs = "48 8d 15 30 00 00 00"
    lhs = "48 8d 0d 36 00 00 00"
    module, symbol = "ucrtbase.dll", "_assert"
    end = "90"
    if kind == "returns":
        end = "48 83 c4 28 c3"
    elif kind == "alternate":
        prologue += " 85 c9 74 06"
    elif kind == "missing":
        number = ""
    elif kind == "reused":
        lhs = "48 89 d1"
    elif kind == "truncation":
        rhs = "ba 02 00 00 00"
    elif kind == "module":
        module = "another.dll"
    elif kind == "width":
        number = "66 41 b8 15 00"
    elif kind == "copy":
        rhs = "48 89 da"
    elif kind == "other":
        module, symbol = "kernel32.dll", "QueryPerformanceCounter"
        number, rhs, lhs = "", "", "48 8d 0d 36 00 00 00"
    head = bytes.fromhex(" ".join((prologue, number, rhs, lhs)))
    site = 0x1000 + len(head)
    code = head + b"\xff\x15" + struct.pack("<i", 0x2160-site-6) + bytes.fromhex(end)
    data, _ = program([code, b"\xc3"])
    add_crt_import(data, module, symbol, delayed=kind=="delayed", writable=kind=="writable")
    return data, site, f"iat[{module}!{symbol}]("


def check(exe, root):
    path = root / "import.dll"
    # A repeated exact import can refer back to its RVA within this
    # string only. A second thunk and a new page both need the name.
    for second in (0x1020, 0x1030):
        calls = (bytes.fromhex("48 83 ec 28") + direct(232, 0x1004, 0x1020) +
                 direct(232, 0x1009, second) + bytes.fromhex("48 83 c4 28 c3"))
        data, _ = program([calls] + [b"\xff\x25"+struct.pack("<i", 0x2160-ip-6) for ip in (0x1020, 0x1030)])
        add_crt_import(data, "kernel32.dll", "GetLastError")
        path.write_bytes(data)
        opts = [exe, path, "--explain=entry", "--detail=full"]
        full = subprocess.check_output(opts)
        assert full.count(b"kernel32.dll!GetLastError") == (1 if second == 0x1020 else 2), full
        assert full.count(b"call(image+") == 2
        alone = subprocess.check_output([*opts, "--native-limit=1", "--native-skip=2"])
        assert b"kernel32.dll!GetLastError" in alone

    for kind in ("", "returns", "copy", "other", "module", "writable", "delayed", "reused",
                 "missing", "width", "alternate", "truncation"):
        data, site, want = make(kind)
        path.write_bytes(data)

        def query(*options):
            qs = b"explain detail=full entry 100\nexplain entry 100\nexplain entry 1\nexplain detail=full entry 100\nexplain entry 100\n"
            result = subprocess.check_output([exe, path, "--json=v1", "--session=full", *options],
                input=qs, timeout=20, env=dict(os.environ, DFA_CACHE=str(root/"cache")))
            a, b, _, again, second = map(json.loads, result.splitlines())
            assert a == again and b == second, (kind, b, second)
            return b

        p = query()
        mapped = query("--source-map")
        text = "\n".join(x["text"] for x in p["lines"])
        assert [v["text"] for v in p["lines"]] == [v["text"] for v in mapped["lines"]]
        if kind not in ("", "returns", "copy", "other"):
            assert want not in text, (kind, text)
            continue
        assert want in text and "noreturn" not in str(p), (kind, p)
        assert ("partial" in p["scope"]) == (kind != "returns"), (kind, p)
        pairs = [(line, src) for item in mapped["lines"]
                 for line, src in zip(item["text"].splitlines(), item["src"], strict=True)]
        statement, = [(line, src) for line, src in pairs if want in line]
        if kind == "other":
            assert statement[1] == [0x1004, site], statement
        else:
            assert statement[0].endswith(",21)"), statement
            assert statement[1] == [0x1004, 0x100a, site-7, site], statement


def staged_import(exe, root):
    # The second argument of an ordinary import is set up before
    # the intervening single-argument helper. It must be retained as
    # a separate assignment if the first helper is closed.
    path = root / "staged.dll"
    binary = bytes.fromhex

    def inspect(module="user32.dll", name="DrawFocusRect", *, inner="8b01 c3",
                before="4889d9 4889fa", after="4889f1", thunk=False, **options):
        leaf = binary(inner)
        prefix = binary("4883ec28 "+before)
        site = 0x1010+len(prefix)
        caller = prefix+direct(0xe8, site, 0x1000)+binary(after)
        here = 0x1010+len(caller)
        end = binary("4883c428 c3")
        if thunk:
            later = direct(0xe8, here, 0x1040)
            pad = binary("90")*(0x1040-here-len(later)-len(end))
            stub = binary("ff25")+struct.pack("<i", 0x2160-0x1046)
            data, entries = program([leaf, caller+later+end+pad, stub])
            assert entries[2] == 0x1040
        else:
            later = binary("ff15")+struct.pack("<i", 0x2160-here-6)
            data, entries = program([leaf, caller+later+end])
        struct.pack_into("<I", data, 0x98+16, entries[1])
        append_unwind(data, ["01000000", "01040100 04420000"]+["01000000"]*int(thunk))
        add_crt_import(data, module, name, **options)
        path.write_bytes(data)
        q = f"explain call:rva:{site:x} 1"
        queries = [q, "explain entry 48", q, "explain entry 48", q]
        a, b, c, d, e = [text(r) for r in run(exe, path, queries, mode="--session")]
        assert a == c == e and b == d
        return a, b

    for options in ({}, dict(thunk=True), dict(module="KERNEL32.dll", name="FileTimeToSystemTime"),
                    dict(module="gdi32.dll", name="GetTextMetricsW"),
                    dict(module="advapi32.dll", name="EqualSid"), dict(module="USER32.dll")):
        for result in inspect(**options):
            assert "sub_1000(rbx)" in result and "rdx=rdi" in result, (options, result)
    for options in (dict(module="another.dll"), dict(name="drawfocusrect"), dict(name="IsRectEmpty"),
                    dict(name="wsprintfA"), dict(name="PtInRect"), dict(name="SetRect"),
                    dict(writable=True), dict(delayed=True), dict(thunk=True, delayed=True),
                    dict(inner="31d2 8b01 c3"), dict(after="4889f1 31d2"),
                    dict(after="4889f1 b202"), dict(after="4889f1 ffd6")):
        for result in inspect(**options):
            assert "sub_1000(" not in result, (options, result)


def imported_wrapper(exe, path):
    # Each wrapper calls an imported function and returns an unrelated
    # result. A declaration never supplies a missing local definition.
    B = bytes.fromhex
    regs = "31c9 31d2 4531c0 4531c9"
    fifth = " c744242001000000"
    sixth = " c744242800000000"

    def inspect(name, setup="", *, module="USER32.dll", room=56, via=False, site_view=False, **options):
        start = B("4883ec")+bytes([room])+B(setup)
        if via:
            body = start+B("488b05")+struct.pack("<i", 0x2160-0x1000-len(start)-7)+B("ffd0")
        else:
            body = start+B("ff15")+struct.pack("<i", 0x2160-0x1000-len(start)-6)
        body += B("b805000000 4883c4")+bytes([room])+B("c3")
        entry = (0x1000+len(body)+15) & ~15
        prefix = B("4883ec28 ffd3")
        pc = entry+len(prefix)
        caller = prefix+direct(0xe8, pc, 0x1000)+B("4889c3 4883c428 c3")
        data, entries = program([body, caller])
        assert entries[1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, [f"01040100 04{(room//8-1)*16+2:02x}0000", "01040100 04420000"])
        add_crt_import(data, module, name, **options)
        path.write_bytes(data)
        if site_view:
            site = 0x1000+len(start)
            target = f"explain call:rva:{site:x} 1"
            commands = [target, "explain 1000 48", "explain detail=full 1000 48", target]
            raw = subprocess.check_output([exe, path, "--json=v1", "--session", "--source-map"],
                                          input=("\n".join(commands)+"\n").encode())
            first, whole, plain, final = map(json.loads, raw.splitlines())
            assert all("error" not in q for q in (first, whole, plain, final)), raw
            assert first["lines"] == final["lines"] and len(first["lines"]) == 1
            for query in (first, whole, plain, final):
                hits = [loc for line in query["lines"] for loc in line["src"] if site in loc]
                assert len(hits) == 1, (query, site)
            if name == "SetRect" and module == "USER32.dll" and setup == regs+fifth:
                assert first["lines"][0]["src"][0] == [0x1004, 0x1006, 0x1008, 0x100b, site]
                assert text(first) in text(whole)
            return text(first)
        query = f"explain call:rva:{pc:x} 1"
        a, b, c = run(exe, path, [query, "explain entry 48", query], mode="--session")
        assert text(a) == text(c)
        assert ("sub_1000()" in text(a)) == ("sub_1000()" in text(b)), (a, b)
        return text(a)

    def point(name, setup="", **kwargs):
        return inspect(name, setup, site_view=True, **kwargs)

    assert point("GetActiveWindow") == "iat[USER32.dll!GetActiveWindow]()"
    assert point("GetCursorInfo", "488d4c2420").endswith("(rsp+32)")
    rect = point("SetRect", regs+fifth)
    assert rect == "iat[USER32.dll!SetRect](0,0,0,0,1)", rect
    # A conditional overwrite can change a value without changing the
    # validity of the fifth slot. Neither arm alone should win.
    both = point("SetRect", regs+" 85ff740a"+fifth+"eb08 c744242002000000")
    assert both.endswith("(0,0,0,0,mem32[rsp+32])"), both
    last = point("SetRect", regs+fifth+" c744242002000000")
    assert last.endswith("(0,0,0,0,2)"), last
    assert point("DrawFocusRect", "4889d9 85ff7405 ba09000000 4889fa").endswith("(rcx,rdx=rdi)")
    assert "](" not in point("DrawFocusRect", "4889d9 85ff7405 ba09000000")
    for bad in (regs, regs+" 6689442420", "31c9 31d2 4531c0"+fifth, regs+" 85ff 7408"+fifth):
        assert "](" not in point("SetRect", bad), bad
    assert "](" not in point("SetRect", regs+fifth, module="MYUSER32.dll")
    assert "](" not in point("PtInRect", regs) and "](" not in point("wsprintfA", regs)
    prefix = " 48c744242001000000"
    for setup in (prefix+sixth, sixth+prefix):
        full = point("CopyFileExW", regs+setup, module="KERNEL32.dll")
        assert full.endswith("(0,0,0,0,1,0)"), full
    for setup in (fifth+sixth, prefix, sixth, prefix+" 85ff 7408"+sixth):
        assert "](" not in point("CopyFileExW", regs+setup, module="KERNEL32.dll")

    def zero(*args, **kwargs):
        return "sub_1000()" in inspect(*args, **kwargs)

    assert zero("GetActiveWindow")
    assert zero("GetCursorInfo", "488d4c2420") and zero("GetCursorInfo", "488d4c2420", via=True)
    assert not zero("GetCursorInfo")
    assert zero("SetRect", regs+fifth)
    for bad in (regs, regs+" 6689442420", "31c9 31d2 4531c0"+fifth, regs+" 85ff 7408"+fifth):
        assert not zero("SetRect", bad), bad
    for args in (dict(writable=True), dict(delayed=True), dict(module="MYUSER32.dll")):
        assert not zero("SetRect", regs+fifth, **args), args
    assert zero("DrawFocusRect", "4889d9 4889fa")
    assert not zero("DrawFocusRect", "4889d9 4889fa", module="OTHER.dll")
    # Fifth is a pointer, sixth a dword. A short store must not count
    # as a whole pointer. Reversing the store order is fine.
    def six(setup, room=56):
        return zero("CopyFileExW", regs+setup, module="kernel32.dll", room=room)
    pointer = " 48c744242001000000"
    assert six(pointer+sixth) and six(sixth+pointer)
    assert not six(pointer, room=40)
    for bad in (fifth+sixth, pointer, sixth, pointer+" 85ff 7408"+sixth):
        assert not six(bad), bad
    # Aggregate and variadic signatures are intentionally excluded.
    assert not zero("PtInRect", regs) and not zero("wsprintfA", regs)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
        staged_import(sys.argv[1], Path(tmp))
        imported_wrapper(sys.argv[1], Path(tmp)/"wrapper.dll")
