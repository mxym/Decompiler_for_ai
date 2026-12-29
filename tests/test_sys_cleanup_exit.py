"""A cleanup-only GCC personality may still have a returning landing pad."""
import json
from pathlib import Path
import subprocess
import struct
import sys
import tempfile

from test_native_callsite import run, text
from test_native_seh import gnu_invoice
from test_native_throw_flow import branch


def image(variant):
    data = gnu_invoice()
    # Protected call, non-returning rethrow, cleanup by resuming unwinding.
    code = bytearray.fromhex("53 4883ec30")
    code += branch(0xe8, 0x1005, 0x10a0)
    code += b"\xff\x15"+struct.pack("<i", 0x2148-0x1010)
    code += b"\xff\x15"+struct.pack("<i", 0x22c0-0x1016)
    record = bytearray.fromhex("19 05 02 00 05 52 01 30 d0 10 00 00 ff ff 01 04 05 05 10 00")
    if variant == "returning":
        code[16:22] = bytes.fromhex("4883c430 5b c3")
    elif variant == "alternate":
        code[16:16] = b"\x74\x06"
        struct.pack_into("<i", code, 20, 0x22c0-0x1018)
        code += bytes.fromhex("4883c430 5b c3")
    elif variant == "catch":
        record[12:] = bytes.fromhex("ff 9b 0c 01 04 05 05 10 01 01 00 00 00 00 00")
    elif variant == "overlap":
        record[-2] = 12
    elif variant == "unknown":
        data[0x572] = ord("!")
    elif variant == "bad_prologue":
        record[5] = 0x42
    elif variant == "indirect":
        code[16:18] = bytes.fromhex("ffe0")
    elif variant == "branch":
        code[10:16] = b"\x75\x04\x90\x90\x90\x90"
    elif variant == "shared":
        record[15:] = bytes.fromhex("08 05 05 10 00 0a 06 10 00")
    elif variant == "straight":
        pass
    else:
        raise AssertionError(variant)
    data[0x200:0x200+len(code)] = code
    data[0x440:0x440+len(record)] = record
    caller = branch(0xe8, 0x1050, 0x1000)+branch(0xe8, 0x1055, 0x10b0)+b"\xc3"
    data[0x250:0x250+len(caller)] = caller
    struct.pack_into("<6I", data, 0x400, 0x1000, 0x1000+len(code), 0x2040, 0x1050, 0x105b, 0)
    return data


def pad_history(kind):
    data = gnu_invoice()
    body = bytearray.fromhex("53 4883ec30")
    slot = 24 if kind == "shadow" else 32
    save = bytes.fromhex("488d442428 48894424")+bytes([slot])
    if kind != "incoming":
        body += save
    if kind == "alias":
        body += bytes.fromhex("4889540428")
    if kind == "part":
        body += bytes.fromhex("c6442420 09")
    sites = [len(body)]
    body += branch(0xe8, 0x1000+sites[-1], 0x10a0)
    if kind in ("two", "span", "incoming"):
        body += bytes.fromhex("4889542420")
        sites.append(len(body))
        body += branch(0xe8, 0x1000+sites[-1], 0x10a0)
    # A write on normal return has no path to the landing pad.
    body += bytes.fromhex("48c7442420 e8030000 4883c430 5b c3")
    pad = len(body)
    if kind == "clobber":
        body += bytes.fromhex("4889542420")
    if kind == "reg":
        body += bytes.fromhex("4889c1")
    else:
        body += bytes.fromhex("488b4c24")+bytes([slot])
    use = 0x1000+len(body)
    body += branch(0xe8, use, 0x10b0)
    body += b"\xff\x15"+struct.pack("<i", 0x22c0-use-11)
    rows = bytearray()
    if kind == "span":
        rows += bytes([sites[0], sites[-1]+5-sites[0], pad, 0])
    else:
        for at in sites:
            rows += bytes([at+(kind == "interior"), 5, pad, 0])
    record = bytes.fromhex("19 05 02 00 05 52 01 30 d0 10 00 00 ff ff 01")+bytes([len(rows)])+rows
    data[0x200:0x200+len(body)] = body
    data[0x440:0x440+len(record)] = record
    struct.pack_into("<II", data, 0x98+136, 0x2000, 12)
    struct.pack_into("<III", data, 0x400, 0x1000, 0x1000+len(body), 0x2040)
    return data, use, slot


def check_history(exe, root):
    for kind in ("plain", "two", "span", "alias", "part", "shadow", "clobber", "reg", "incoming", "interior"):
        data, use, slot = pad_history(kind)
        path = root/f"history-{kind}.dll"
        path.write_bytes(data)
        query = f"origin {use:x},rcx"
        mem = f"origin {use:x},mem64[rsp+0x{slot:x}]"
        reg, explicit, calls, again = run(exe, path, [query, mem, "calls direct:1000", query])
        assert reg == again and "earlier:" not in text(calls)
        for item in (reg, explicit):
            expected = kind in ("plain", "two", "span", "alias") or (kind == "reg" and item is explicit)
            assert ("earlier:" in text(item)) == expected, (kind, item)
            assert "3e8" not in text(item).lower(), (kind, item)
            if expected:
                assert "stack value unresolved" in item["scope"] and "may write" in item["scope"], item
                count = 2 if kind in ("two", "span") else 1
                assert text(item).count("earlier:") == count and "lea rax" in text(item), item
                assert ("may alias" in text(item)) == (kind == "alias"), item
        if kind == "reg":
            assert "lea" not in text(reg) and "mov rcx, rax" in text(reg), reg
        if kind in ("two", "span", "alias"):
            pages = run(exe, path, [query+" 1"]+["next"]*(len(reg["lines"])-1))
            assert [line for page in pages for line in page["lines"]] == reg["lines"], pages
            assert all(page["limited"] for page in pages[:-1]) and not pages[-1]["limited"], pages


def shared_landing(landing=True):
    # The instruction after a normal return establishes an argument.
    # A throw into the same label skips that definition.
    data = gnu_invoice()
    code = bytearray.fromhex("53 4883ec30")
    code += branch(0xe8, 0x1005, 0x10a0)
    code += bytes.fromhex("ba05000000 eb00 488b449108")
    code += branch(0xe8, 0x1016, 0x10b0)
    code += bytes.fromhex("4883c430 5b c3")
    rows = bytes((5, 5, 17 if landing else 0, 0))
    record = bytes.fromhex("19 05 02 00 05 52 01 30 d0 10 00 00 ff ff 01 04") + rows
    data[0x200:0x200+len(code)] = code
    data[0x440:0x440+len(record)] = record
    struct.pack_into("<II", data, 0x98+136, 0x2000, 12)
    struct.pack_into("<III", data, 0x400, 0x1000, 0x1000+len(code), 0x2040)
    return data


def check_shared_landing(exe, root):
    path = root / "shared-landing.dll"
    queries = ["explain 1000", "decompile 1000", "fields 1000", "origin 1016,rdx",
               "guards 1016", "function-asm 1000", "handlers 1000"]
    for landing in (True, False):
        path.write_bytes(shared_landing(landing))
        answers = run(exe, path, queries)
        assert answers == run(exe, path, queries[::-1])[::-1]
        brief, full, fields, origin, _, raw, handlers = answers
        assert bool(handlers["lines"]) == landing and "rdx*4" in text(raw)
        for answer in (brief, full, fields):
            assert ("rdx*4" in text(answer)) == landing, answer
        if not landing:
            assert "[rcx+28]" in text(brief) and "[rcx+28]" in text(full)
            assert "+0x1c" in text(fields)
        assert "mov edx, 0x05" in text(origin), origin
        assert ("additional sources unresolved" in origin["scope"]) == landing, origin


def check(exe, root):
    check_shared_landing(exe, root)
    check_history(exe, root)
    for kind in ("straight", "shared", "branch", "returning", "alternate", "catch", "overlap",
                 "unknown", "bad_prologue", "indirect"):
        path = root/f"{kind}.dll"
        path.write_bytes(image(kind))
        before, pads, raw, full, after = run(exe, path, [
            "calls 1050", "handlers 1000", "function-asm 1050", "explain 1050", "calls 1050"])
        stop = kind in ("straight", "shared", "branch")
        assert before == after and len(before["lines"]) == (1 if stop else 2), (kind, before, pads, raw)
        assert ("noreturn" in text(raw)) == stop and ("10b0" in text(full)) != stop, (kind, raw, full)
        if stop:
            assert "GCC LSDA" in pads["scope"] and "cleanup" in text(pads), pads

    # A call selected from a cleanup page belongs to the handler fragment,
    # even if the ordinary function entry is not one of its predecessors.
    path = root/"fragment.dll"
    data = gnu_invoice()
    data[0x220:0x22e] = bytes.fromhex("488b4c2420 4889c3 ff15") + struct.pack("<i", 0x22c0-0x102e)
    path.write_bytes(data)
    query = b"handlers entry\ncalls @2 2\nexplain @call:1 1\nexplain 0x1028 1\nasm @call:1 1\n"
    for mode in ("--session", "--session-compact"):
        proc = subprocess.run([exe, path, mode, "--json-v2", "--source-map"], input=query,
                              capture_output=True, timeout=15, check=True)
        pads, calls, selected, plain, listing = map(json.loads, proc.stdout.splitlines())
        assert "cleanup" in text(pads) and "_Unwind_Resume" in text(calls), (pads, calls)
        assert calls["lines"][0]["at"] == listing["lines"][0]["at"] == "0x1028"
        assert "0x1028" in selected["lines"][0]["src"][0], selected
        assert plain["lines"][0]["at"] == "0x1020", plain


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
