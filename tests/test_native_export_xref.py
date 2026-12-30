"""Static PE fixtures for indexed switch coverage across export boundaries."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_export_loop import exported, leaf, session
from test_native_query import assert_branch_equivalent, program
from test_native_elf import image as elf_image


def branch(at, target, call=False):
    return bytes([0xe8 if call else 0xe9]) + struct.pack("<i", target-at-5)


def fixture(other=b"", code=None, unwind=False):
    data = exported(leaf() if code is None else code, other=0x1080 if other else None)
    data[0x280:0x280+len(other)] = other
    if unwind:
        struct.pack_into("<II", data, 0x98+136, 0x2090, 12)
        struct.pack_into("<III", data, 0x490, 0x1000, 0x1035, 0x20a0)
        struct.pack_into("<I", data, 0x4a0, 1)
    return data


def check(exe, root):
    def query(name, data, expected=0, missing=True, site=0x1032, target=0x1010):
        path = root/(name+".dll")
        path.write_bytes(data)
        cmd = f"xref {target:x} 32"
        row, table, again = session(exe, path, cmd, f"explain {site:x}[*]", cmd)
        assert row == again == session(exe, path, cmd)[0], (name, row, again)
        assert [(r["rva"], r["text"]) for r in row["lines"] if r["text"] == "indirect-jump"] == [
            (site, "indirect-jump")], (name, row)
        reasons = [s for s in row["scope"].split("; ") if s.startswith("unresolved jumps=")]
        assert reasons == ([f"unresolved jumps={expected}"] if expected else []), (name, row)
        assert ("no .pdata roots" in row["scope"]) == missing, (name, row)
        assert row["coverage"] == ("partial" if missing or expected else "reachable_only"), (name, row)
        return row, table

    # A missing unwind table is an independent coverage limitation.
    query("leaf", fixture())
    query("bounded", fixture(unwind=True), missing=False)
    query("tail-entry", fixture(branch(0x1080, 0x1000)))
    query("unknown-elsewhere", fixture(bytes.fromhex("ff e1")), 1)

    # Two physical slots select one destination. The index keeps one edge.
    alias = leaf()
    struct.pack_into("<i", alias, 68, -48)
    _, table = query("alias", fixture(code=alias))
    assert [r["rva"] for r in table["lines"]] == [0x1010, 0x1010], table

    # The LEA falls through to the selector. A loop back to its reload
    # is valid. A second, later label at the indexed load is not.
    inline = bytearray.fromhex(
        "31 c0 48 85 c9 74 29 4c 8d 05 32 00 00 00 8b 11 48 83 fa 01 77 11 "
        "49 63 14 90 4c 01 c2 ff e2 03 41 04 eb 03 33 41 08 "
        "48 8b 49 18 48 85 c9 75 de c3")
    inline = inline.ljust(64, b"\xcc") + struct.pack("<ii", -33, -28)
    query("inline", fixture(code=inline), site=0x101d, target=0x101f)
    # Put the guard and dispatch in different instruction bitmap words.
    def shifted():
        data = fixture(code=b"\xcc"*0x30+inline)
        struct.pack_into("<I", data, 0x440, 0x1030)
        return data

    query("cross-word", shifted(), site=0x104d, target=0x104f)
    inline[0x23] = 0xf2
    query("two-labels", shifted(), 1, site=0x104d, target=0x104f)

    # The second export is visited after the first. Even an entry before
    # the selector reload (or at an arm) can bypass its invariant LEA.
    for dest in (0x1010, 0x101a, 0x1023, 0x102b, 0x1032):
        query(f"enter-{dest:x}", fixture(branch(0x1080, dest)), 1)
    query("call", fixture(branch(0x1080, 0x101a, True)+b"\xc3"), 1)
    query("bounded-entry", fixture(branch(0x1080, 0x101a), unwind=True), 1, missing=False)
    data = fixture(branch(0x1080, 0x1060))
    data[0x260:0x265] = branch(0x1060, 0x101a)
    query("via-gap", data, 1)

    # Both CMOV alternatives become known in the deferred transfer pass.
    late = (bytes.fromhex("48 8d 05") + struct.pack("<i", 0x101a-0x1087) +
            bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1000-0x108e) +
            bytes.fromhex("85 c9 48 0f 44 c2 ff e0"))
    query("late", fixture(late), 1)
    for row in session(exe, root/"late.dll", "xref 1000", "xref 101a"):
        assert any(r["rva"] == 0x1094 and r["text"] == "indirect-jump" for r in row["lines"]), row

    # The TLS callback shares a block with existing local branches.
    data = fixture()
    struct.pack_into("<II", data, 0x98+112+9*8, 0x2090, 40)
    struct.pack_into("<Q", data, 0x490+24, 0x1400020d0)
    struct.pack_into("<QQ", data, 0x4d0, 0x14000101a, 0)
    row, _ = query("tls", data, 1)
    assert "TLS callbacks=1" in row["scope"], row

    # An earlier instruction crosses the export boundary. Its continuation
    # has no recorded branch target inside the body.
    data = fixture(branch(0x1080, 0x1000), b"\xb8\x00"+leaf())
    struct.pack_into("<I", data, 0x440, 0x1002)
    query("overlap", data, 1, site=0x1034, target=0x1012)

    # A known target is still useful when a later iteration loses the base.
    for name, op in (("clobber", "41 89 d0"), ("low-write", "41 b0 00"),
                     ("helper", "ff d0 90"), ("stack", "50 59 90")):
        code = leaf()
        code[0x15:0x18] = bytes.fromhex(op)
        query(name, fixture(code=code), 1)
    code = leaf()
    code[0x18:0x1a] = bytes.fromhex("eb 11")  # Bypass the selector check.
    query("skip-guard", fixture(code=code), 1)


def check_direct_calls(exe, root):
    target = 0x1020
    # All five records point at the same leaf: address, indirect call,
    # two direct calls and a jump. An unrelated unknown jump keeps coverage partial.
    code = (bytes.fromhex("48 8d 05") + struct.pack("<i", target-0x1007) +
            bytes.fromhex("ff d0") + branch(0x1009, target, True) +
            branch(0x100e, target, True) + branch(0x1013, target))
    data, starts = program([code, b"\xc3", bytes.fromhex("ff e0")])
    assert starts == [0x1000, target, 0x1030]
    path = root/"direct-calls.dll"
    path.write_bytes(data)
    commands = (
        "xref call:1020 1", "next", "xref 1020", "xref call:rva:1020", "xref call:1020 1 2",
        "asm 1020 1", "xref call:@1", "asm 1020 1", "xref call:4128", "xref call:dec:4128")
    for mode in ("--session=full", "--session"):
        raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        first, second, full, filtered, empty, _, anchored, _, ambiguous, decimal = map(json.loads, raw.splitlines())
        assert [(r["rva"], r["text"]) for r in full["lines"]] == [
            (0x1000, "address"), (0x1007, "indirect-call"), (0x1009, "call"),
            (0x100e, "call"), (0x1013, "jump")], full
        assert filtered["lines"] == first["lines"]+second["lines"] == [r for r in full["lines"] if r["text"]=="call"]
        assert first["limited"] and first["next_skip"] == 1
        assert not second["limited"] and "next_skip" not in second
        assert not filtered["limited"] and not empty["limited"] and empty["lines"] == []
        assert anchored["lines"] == decimal["lines"] == filtered["lines"]
        assert ambiguous.get("error", "").startswith("ambiguous address: previous JSON dec:4128"), ambiguous
        assert all(row["coverage"] == "partial" for row in (first, second, full, filtered, empty))
        choices = ["explain caller:1020 1", "explain caller:1020,2 1", "explain caller:1020,3 1",
                   "explain caller:1020,4294967295 1", "asm 1020 1", "explain caller:4128,1 1"]
        choices += ["explain caller:1020," + n for n in ("", "0", "-1", "1,2", "1x", "4294967296")]
        raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
                                      input=("\n".join(choices)+"\n").encode(), timeout=30)
        a, b, missing, huge, _, *bad = map(json.loads, raw.splitlines())
        assert [a["call"]["rva"], b["call"]["rva"]] == [0x1009, 0x100e]
        assert all(row["coverage"] == "partial" for row in (a, b, missing, huge))
        for row in (missing, huge):
            assert "call" not in row and not row["lines"] and not row["limited"], row
        assert all(row.get("error") for row in bad), bad
        pending, chosen, ready = map(json.loads, subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
            input=b"xref call:1020 2 &\nexplain caller:1020,2 1\nwait\n", timeout=30).splitlines())
        assert pending.get("pending") == "xref" and ready["lines"] == filtered["lines"]
        assert chosen["call"] == b["call"] and chosen["lines"] == b["lines"]
    single = json.loads(subprocess.check_output(
        [exe, path, "--xref=call:1020", "--json=v1", "--gpu=off"], timeout=30))
    assert [(r["rva"], r["text"]) for r in single["lines"]] == [(0x1009, "call"), (0x100e, "call")]
    assert single["coverage"] == "partial" and not single["limited"]


def caller_fixture():
    # The first use joins two definitions and has a separate guard.
    # The second use of the same callee has a different direct source.
    head = bytes.fromhex("48 83 ec 38 85 c9 74 07 ba 0b000000 eb 05 ba 16000000"
                         "45 85 c0 74 1a 0f 57 c9 c7 44 24 20 11000000")
    first = 0x1000 + len(head)
    code = head + branch(first, 0x1040, True) + bytes.fromhex("ba 37000000")
    second = 0x1000 + len(code)
    code += branch(second, 0x1040, True) + bytes.fromhex("48 83 c4 38 c3")
    data, entries = program([code, bytes.fromhex("8b c2 c3"), bytes.fromhex("ff e0")])
    assert entries == [0x1000, 0x1040, 0x1050]
    return data, first, second


def check_caller_evidence(exe, root):
    data, first, second = caller_fixture()
    path = root / "caller-evidence.dll"
    path.write_bytes(data)
    for mode in ("--session=full", "--session"):
        def ask(*commands):
            text = ("\n".join(commands)+"\n").encode()
            raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"], input=text, timeout=30)
            rows = list(map(json.loads, raw.splitlines()))
            assert len(rows) == len(commands), rows
            return rows

        direct, selected, tail, anchor = ask(
            f"origin rva:{first:x},rdx", "origin caller:1040,rdx 1", "next", "asm @1 1")
        assert direct["lines"] == selected["lines"] + tail["lines"]
        assert selected["limited"] and not tail["limited"] and selected["next_skip"] == 1
        assert [row["rva"] for row in direct["lines"]] == [0x1008, 0x100f]
        assert anchor["lines"] == tail["lines"] and "call" not in tail
        assert selected["call"]["rva"] == first and selected["coverage"] == "partial"
        _, by_row, _, bad, second_use = ask(
            "asm 1040 1", "origin caller:@1,2,edx", "asm 1040 1",
            "origin caller:4160,2,edx", "origin caller:dec:4160,2,edx")
        assert by_row["lines"] == second_use["lines"] == [{"rva": second-5, "text": "mov edx, 0x37"}]
        assert by_row["call"]["rva"] == second and "ambiguous" in bad["error"]
        for op in ("xmm1.f32", "mem32[rsp+32]"):
            expected, actual = ask(f"origin rva:{first:x},{op}", f"origin caller:1040,1,{op}")
            assert actual["lines"] == expected["lines"] and actual["lines"], actual
            assert actual["call"] == selected["call"]
        guard, via_call = ask(f"guards rva:{second:x}", "guards caller:1040,2")
        expected = "r8d!=0" if mode == "--session" else "test r8d"
        assert via_call["lines"] == guard["lines"] and expected in guard["lines"][0]["text"]
        assert via_call["call"] == by_row["call"] and via_call["coverage"] == "partial"
        pending, result, ready = ask("xref call:1040 2 &", "origin caller:1040,2,edx", "wait")
        assert pending.get("pending") == "xref" and len(ready["lines"]) == 2
        assert result["call"] == by_row["call"] and result["lines"] == by_row["lines"]
        missing = ask("origin caller:1040,3,edx", "guards caller:1040,3")
        assert all("call" not in r and not r["lines"] and r["coverage"] == "partial" for r in missing)
        invalid = ask(*(f"origin caller:{arg}" for arg in (
            "1040", ",edx", "1040,1", "1040,0,r8", "1040,,r8", "1040,2,", "1040,1,2,r8",
            "1040,2,xmm4.f33", "1040,mem16[x]", "1040,rdX")))
        assert all(r.get("error") for r in invalid), invalid
        a, b = ask("origin caller:1040,rdx 1 0 1000", "next")
        assert a["lines"] + b["lines"] == direct["lines"]
    item = json.loads(subprocess.check_output(
        [exe, path, "--origin=caller:1040,rdx", "--native-limit=1", "--native-skip=1", "--json=v1"]))
    assert item["lines"] == tail["lines"] and item["call"] == selected["call"]


def check_compact_guards(exe, root):
    path = root / "integer-edges.dll"
    cases = (
        ("85 c9 74", "ecx==0", "ecx!=0"),
        ("80 39 00 75", "mem8[rcx]!=0", "mem8[rcx]==0"),
        ("83 f9 ff 7e", "i32(ecx)<=-1", "i32(ecx)>-1"),
        ("66 41 83 fb ff 72", "u16(r11w)<0xffff", "u16(r11w)>=0xffff"),
        ("44 39 d1 74", "ecx==r10d", "ecx!=r10d"),
        ("66 41 f7 43 fc 00 80 75", "(mem16[r11-4]&0x8000)!=0", "(mem16[r11-4]&0x8000)==0"),
        ("48 83 7c c1 e0 00 74", "mem64[rcx+rax*8-32]==0", "mem64[rcx+rax*8-32]!=0"),
        ("f6 c1 80 78", "i8(cl&0x80)<0", "i8(cl&0x80)>=0"),
        ("48 83 f9 80 7c", "i64(rcx)<-128", "i64(rcx)>=-128"),
        ("84 cd 74", "(ch&cl)==0", "(ch&cl)!=0"),
        ("66 0f 2e c1 74", "!islessgreater(xmm0.f64,xmm1.f64)", "islessgreater(xmm0.f64,xmm1.f64)"),
        ("0f 2f c1 72", "!(xmm0.f32>=xmm1.f32)", "xmm0.f32>=xmm1.f32"),
        ("0f 2e c0 7a", "isnan(xmm0.f32)", "!isnan(xmm0.f32)"),
        ("c5 f9 2e 01 77", "xmm0.f64>f64[rcx]", "!(xmm0.f64>f64[rcx])"),
    )
    raw = ("44 39 d1 7c", "85 41 08 74", "66 0f 2e c1 90 74", "85 c9 b9 07 00 00 00 75",
           "3c 01 78", "83 f8 01 7a",
           "65 83 39 00 74", "31 c0 74", "67 83 79 04 00 74", "39 c8 ff c1 76")
    bodies = [bytes.fromhex(x+" 01 c3 c3") for x in (*[s for s, _, _ in cases], *raw)]
    data, starts = program(bodies)
    path.write_bytes(data)
    edges = [(start+len(blob)-4, start+len(blob)-1) for blob, start in zip(bodies, starts)]
    commands = "".join(f"guards {to:x}\nbranch @1\nasm @1 1\nguards {to-1:x}\n" for _, to in edges)
    def run(mode):
        answers = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"], input=commands.encode(), timeout=30)
        return list(map(json.loads, answers.splitlines()))
    compact = run("--session")
    full = run("--session=full")
    for i, ((branch_pc, to), start) in enumerate(zip(edges, starts)):
        a, detail, asm, b = compact[4*i:4*i+4]
        assert a["lines"][0]["rva"] == b["lines"][0]["rva"] == branch_pc
        assert_branch_equivalent(full[4*i+1], detail, branch_pc, to)
        assert asm["lines"] == full[4*i+2]["lines"] and asm["lines"][0]["rva"] == branch_pc
        if i < len(cases):
            _, yes, no = cases[i]
            assert a["lines"][0]["text"] == f"{yes} @0x{start:x} ->0x{to:x}", a
            assert b["lines"][0]["text"] == f"{no} @0x{start:x} else 0x{to:x}", b
        else:
            for item, other in ((a, full[4*i]), (b, full[4*i+3])):
                assert other["lines"] == [dict(item["lines"][0], at=f"0x{branch_pc:x}")], other


def check_direct_address_domain(exe, root):
    path = root/"call-domain.elf"
    data = elf_image(0)
    path.write_bytes(data)
    commands = ["xref call:1020 1", "xref call:sym:currency", "next",
                "xref sym:currency", "xref call:0", "xref call:1040"]
    error = "call: requires a direct code address"
    for mode in ("--session=full", "--session"):
        raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        first, data_error, second, address, header_error, empty = map(json.loads, raw.splitlines())
        assert first["limited"] and first["next_skip"] == 1, first
        assert [row["rva"] for row in first["lines"]+second["lines"]] == [0x1000, 0x1030]
        assert data_error.get("error") == header_error.get("error") == error, (data_error, header_error)
        assert [(row["rva"], row["text"]) for row in address["lines"]] == [(0x1005, "address")]
        raw = subprocess.check_output([exe, path, "--json=v1", mode, "--gpu=off"],
            input=b"explain caller:sym:add_tax 1\nexplain caller:1020,2 1\nexplain caller:sym:currency 1\n",
            timeout=30)
        a, b, invalid = map(json.loads, raw.splitlines())
        assert a["call"]["rva"] == 0x1000 and "add_tax" in a["lines"][0]["text"], a
        assert b["call"]["rva"] == 0x1030 and invalid["error"] == error
        origin, by_symbol, bad = map(json.loads, subprocess.check_output(
            [exe, path, "--json=v1", mode, "--gpu=off"],
            input=b"origin 1030,rdi\norigin caller:sym:add_tax,2,rdi\nguards caller:sym:currency\n",
            timeout=30).splitlines())
        assert origin["lines"] == by_symbol["lines"] and by_symbol["call"] == b["call"]
        assert bad["error"] == error
        assert empty["lines"] == [] and "error" not in empty, empty

    # The executable segment covers RVA 0x1080 only in memory: no file
    # byte backs it. This is distinct from an ordinary readonly section.
    response=subprocess.run([exe, path, "--xref=call:rva:1080", "--json=v1", "--gpu=off"],
                            capture_output=True, text=True, timeout=30)
    assert response.returncode == 3 and not response.stdout and error in response.stderr, response

    # In a different image RVA zero is backed by executable bytes. It is
    # a valid direct target, independent of the image-header address.
    struct.pack_into("<QQ", data, 24, 0x10, 64)
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHHH", data, 56, 3, 0, 0, 0)
    struct.pack_into("<I", data, 64, 0)
    struct.pack_into("<QQ", data, 64+56+16, 0, 0)
    data[0x200:0x280] = b"\xcc"*0x80
    data[0x200] = 0xc3
    data[0x210:0x216] = branch(0x10, 0, True)+b"\xc3"
    path.write_bytes(data)
    response=json.loads(subprocess.check_output(
        [exe, path, "--xref=call:rva:0", "--json=v1", "--gpu=off"], timeout=30))
    assert [(row["rva"], row["text"]) for row in response["lines"]] == [(0x10, "call")], response


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        os.environ["DFA_CACHE"] = temp
        exe, root = Path(sys.argv[1]).resolve(), Path(temp)
        check(exe, root)
        check_direct_calls(exe, root)
        check_direct_address_domain(exe, root)
        check_caller_evidence(exe, root)
        check_compact_guards(exe, root)
