"""Windows dump module mapping. Test code consists of static fixture bytes."""
import json
import os
from pathlib import Path
from struct import pack, pack_into, unpack_from
import subprocess
import sys
import tempfile

from test_native_query import image

BASE = 0x7ff612340000
SECOND = 0x7ffaabcd0000


def dump(modules, spans, *, large=True):
    # Intentionally put a heap record before the image. No part of its
    # contents should become a candidate for an image or section search.
    buf = bytearray(32 + 2 * 12)
    pack_into("<4sIII", buf, 0, b"MDMP", 0xa793, 2, 32)
    table = len(buf)
    pack_into("<III", buf, 32, 4, 4 + 108*len(modules), table)
    buf += pack("<I", len(modules)) + bytes(108*len(modules))
    for i, (addr, name) in enumerate(modules):
        pack_into("<QIIII", buf, table+4+108*i, addr, 0x3000, 0, 0, len(buf))
        raw = name.encode("utf-16le")
        buf += pack("<I", len(raw)) + raw + bytes(2)
        buf += bytes(-len(buf)%4)
    mem = len(buf)
    count = len(spans)
    size = (16 if large else 4) + count*16
    pack_into("<III", buf, 44, 9 if large else 5, size, mem)
    buf += pack("<QQ", count, mem+size) if large else pack("<I", count)
    file = mem + size
    for start, data in spans:
        buf += pack("<QQ", start, len(data)) if large else pack("<QII", start, len(data), file)
        file += len(data)
    buf += b"".join(data for _, data in spans)
    return buf


def fixture(large=True, split=True, duplicate=False, header=True):
    headers = image()[:0x200]
    pack_into("<II", headers, 0x98+240+16, 0, 0)
    first = b"\xe8\x1b\0\0\0\xc3" + b" A"
    second = b"B" + bytes.fromhex("41 b8 03000000 c3")
    code = b"\xb8\x2a\0\0\0\xc3"
    other = b"\xb8\x15\0\0\0\xc3"
    spans = [(0x10000, b"invoice heap\0")]
    if header:
        spans += [(BASE, headers[:0x80]), (BASE+0x80, headers[0x80:])]
    spans += [(BASE+0x1000, first), (BASE+(0x1010 if split else 0x1008), second),
              (BASE+0x1020, code), (BASE+0x2000, b"invoice print\0"),
              (BASE+0x2080, "invoice note".encode("utf-16le")),
              (SECOND, headers), (SECOND+0x1000, other), (SECOND+0x2000, b"invoice DLL\0")]
    if not large:
        spans = list(reversed(spans))
    name = "\u5de5\u5177.exe"
    return dump([(BASE, "D:\\project\\" + name),
                 (SECOND, name if duplicate else "Totals.DLL")], spans, large=large)


def check(exe, root):
    src = root / "test.dmp"
    env = dict(os.environ, DFA_CACHE=str(root / "index"))

    def run(*args, data=None, code=0):
        p = subprocess.run([exe, src, *(("--json=v1",) if data is not None else ()), *args], capture_output=True, env=env, input=data, timeout=30)
        assert p.returncode == code, (args, p)
        return p

    def query(*args):
        return json.loads(run(*args, "--json=v1").stdout)

    def session(*commands, module="", limit=1):
        opts = ["--module="+module] if module else []
        data = ("\n".join(commands)+"\n").encode()
        p = run(*opts, "--gpu=off", "--session", f"--native-limit={limit}", data=data)
        rows = list(map(json.loads, p.stdout.splitlines()))
        assert len(rows) == len(commands), rows
        return rows

    # Path discovery is confined to the selected image, including
    # captures without a PE header. Never scan the heap or module list.
    paths = dump([(BASE, "D:\\source\\app.exe"), (SECOND, "Other.dll")],
                 [(0x10000, b"F:\\private\\heap.cpp\0"),
                  (SECOND+0x1000, b"E:\\other\\second.dll\0"),
                  (BASE+0x2000, b"C:\\code\\first.exe\0")])
    src.write_bytes(paths)
    assert [p["path"] for p in query("--header=paths")["paths"]] == ["C:\\code\\first.exe"]
    assert [p["path"] for p in query("--header=paths", "--module=Other.dll")["paths"]] == ["E:\\other\\second.dll"]

    for large in (True, False):
        data = fixture(large=large)
        src.write_bytes(data)
        label = query("--header")
        assert label["format"] == "MDMP" and label["entry_rva"] == 0x1000, label
        assert label["module"] == "\u5de5\u5177.exe" and label["image_base"] == BASE, label
        assert label["modules"] == 2 and 0x200 < label["captured_bytes"] < 0x400
        assert label["unbacked_code"][0]["rva"] == 0x1008
        listing = query("--header=modules")
        items = [{"image_base": BASE, "module": label["module"], "image_size": 0x3000},
                 {"image_base": SECOND, "module": "Totals.DLL", "image_size": 0x3000}]
        assert listing == {"format": "MDMP", "modules": 2, "items": items}, listing
        head = query("--header=modules", "--native-limit=1")
        tail = query("--header=modules", "--native-skip=1")
        assert head["items"] + tail["items"] == items and head["next_skip"] == 1 and "next_skip" not in tail
        assert query("--header=modules", "--native-skip=4294967295")["items"] == []
        assert b"0x7ffaabcd0000  Totals.DLL" in run("--header=modules").stdout
        run("--header=modules", "--module=totals.dll", code=2)
        run("--header=modules", "--header=paths", code=2)
        assert query("--header", "--module=totals.dll")["image_base"] == SECOND
        assert query("--header", "--module=0x%x" % SECOND)["module"] == "Totals.DLL"
        assert query("--header", "--module="+label["module"]) == label
        assert "not found" in run("--header", "--module=missing", code=3).stderr.decode()
        # Both modules contain code at +1000. The second one returns
        # 21, the first calls a function. A cursor is a new CLI process.
        va = f"va:{SECOND+0x1000:x}"
        selector = "--module="+va
        assert query("--header", selector)["image_base"] == SECOND
        assert query("--header", f"--module=va:dec:{SECOND+0x2fff}")["image_base"] == SECOND
        assert b"outside" in run("--header", f"--module=va:{SECOND+0x3000:x}", code=3).stderr
        assert b"outside" in run("--bytes=va:10000", code=3).stderr
        run("--bytes="+va, f"--module=0x{BASE:x}", code=3)
        run("--header", "--module=va:0x", code=3)
        assert b"not captured" in run(f"--bytes=va:{SECOND+0x1200:x}", code=3).stderr
        header, reply = query("--header", selector), query("--explain="+va)
        assert header["image_base"] == SECOND and "21" in str(reply["lines"])
        assert query("--explain="+va, "--detail=full") == query("--explain=1000", "--detail=full", selector)
        assert query("--origin="+f"va:0x{SECOND+0x1005:x},eax") == query("--origin=1005,eax", selector)
        assert query("--xref=call:"+va) == query("--xref=call:1000", selector)
        for flag in ("--bytes=", "--asm=", "--asm=linear:"):
            page = query(flag+va, "--native-limit=1")
            assert page["next_address"].startswith("va:"), page
            more = query(flag.removesuffix("linear:")+page["next_address"])
            if flag == "--bytes=":
                assert page["bytes"]+" "+more["bytes"] == "b8 15 00 00 00 c3"
            else:
                assert page["lines"]+more["lines"] == query(flag+"1000", selector)["lines"]
        one, two = session("bytes entry", "search invoice", module=va)
        assert one["bytes"] == "b8" and two["hits"][0]["offset"] == data.index(b"invoice DLL")
        assert query("--search=invoice", selector) == query("--search=invoice", "--module=totals.dll")

        args = (f"--bytes=va:{BASE + 0x1020:x}", "--native-limit=6")
        assert query(*args)["bytes"] == "b8 2a 00 00 00 c3"
        assert query("--bytes=entry", "--module=totals.dll")["bytes"].startswith("b8 15")
        assert "call" in query("--asm=entry")["lines"][0]["text"]
        assert "42" in str(query("--explain=1020"))
        assert "+0x1020" in str(query("--calls=entry"))
        assert any(line["rva"] == 0x1000 for line in query("--xref=1020")["lines"])
        assert not query("--xref=1020", "--module=totals.dll")["lines"]
        selected = query("--origin=caller:1020,rcx")
        assert selected["call"]["rva"] == 0x1000
        assert selected["lines"] == query("--origin=1000,rcx")["lines"]
        assert b"direct code address" in run("--guards=caller:1020", "--module=totals.dll", code=3).stderr
        assert "call" not in query("--guards=caller:1000", "--module=totals.dll")
        for opt in (("--bytes=1008",), ("--asm=100a",), ("--explain=100f", "--detail=full")):
            assert "not captured" in run(*opt, code=3).stderr.decode()
        gap, fragment, group = session("asm func:1008", "explain detail=full entry 1 0 1008",
                                       "asm func:entry,1008,1020")
        first, missing, last = group["functions"]
        assert missing["answer"] == fragment == gap and "+0x1008 .text not captured" in gap["error"]
        assert first["answer"]["lines"] and last["answer"]["lines"], group
        full = query("--asm=section:.text", "--native-limit=all")
        assert "not captured" in full["scope"]
        assert {0x1000, 0x1010, 0x1020} <= {x["rva"] for x in full["lines"]}
        page = query("--asm=section:.text", "--native-limit=1")
        got = page["lines"]
        while page["limited"]:
            assert len(got) <= len(full["lines"])
            page = query("--asm="+page["next_address"], "--native-limit=1")
            got.extend(page["lines"])
        assert got == full["lines"]
        hits = list(map(json.loads, run("--search=invoice", "--json=v1").stdout.splitlines()))
        assert len(hits) == 2 and any(hit["encoding"] == "utf16le" for hit in hits), hits
        assert all("heap" not in h["context"] and "DLL" not in h["context"] for h in hits), hits
        for h, rva in zip(hits, [0x2000, 0x2080]):
            assert (h["at"], h["rva"], h["va"]) == ("rva:"+hex(rva), rva, hex(BASE+rva)), h
            assert h["section"] == ".rdata", h
        selected = run("--search=invoice", "--json=v1", "--region=.rdata").stdout
        assert list(map(json.loads, selected.splitlines())) == hits
        a, b, gap = session("search invoice", "next", "search region=.text AB")
        assert a.get("partial") and a["limited"] and b.get("partial"), (a, b)
        assert [h["offset"] for p in (a, b) for h in p["hits"]] == [h["offset"] for h in hits]
        assert not gap["hits"] and gap.get("partial"), gap
        one, = session("search invoice", module="totals.dll")
        assert one["hits"][0]["offset"] == data.index(b"invoice DLL"), one
        run("--search=AB", "--region=.text", code=1)
        run("--search=heap", code=1)
        # The exported file is again a minidump. It cannot contain the
        # extra heap range or a path from the original module list.
        dest = root / ("ledger64.dmp" if large else "ledger.dmp")
        arg = "--dump-image="+str(dest)
        written = query(arg)
        assert written == {"module": label["module"], "captured_bytes": label["captured_bytes"]}, written
        before = dest.read_bytes()
        assert before.startswith(b"MDMP") and b"heap" not in before and b"invoice DLL" not in before
        assert "project".encode("utf-16le") not in before
        assert b"new path" in run(arg, code=3).stderr and before == dest.read_bytes()
        run(arg, "--header", code=2)
        raw = subprocess.check_output([exe, dest, "--header", "--json=v1"])
        saved = json.loads(raw)
        assert saved["modules"] == 1 and saved["image_base"] == BASE
        assert saved["unbacked_code"] == label["unbacked_code"]
        assert json.loads(subprocess.check_output([exe, dest, "--explain=1020", "--detail=full", "--json=v1"])) == query("--explain=1020", "--detail=full")

    # Adjacent records form a single instruction span. Report its first
    # missing byte only when decoding actually requires another byte.
    spans = [(BASE, image()[:0x200]), (BASE+0x1002, b"\0\0"),
             (BASE+0x1000, b"\xe8\x1b"), (BASE+0x1020, b"\x60")]
    src.write_bytes(dump([(BASE, "report.exe")], spans))
    a, b, c, batch, invalid = session("explain entry", "explain detail=full entry", "asm func:entry",
                                       "asm func:entry,1020", "explain 1020")
    assert a == b == c == batch["functions"][0]["answer"] and "+0x1004 .text not captured" in a["error"]
    assert "error" in invalid and "not captured" not in invalid["error"], invalid
    error = run("--explain=entry", "--json=v1", code=3)
    assert not error.stdout and json.loads(error.stderr)["error"]["message"] == a["error"]
    spans.append((BASE+0x1004, b"\0\xc3"))
    src.write_bytes(dump([(BASE, "report.exe")], spans))
    assert "call" in query("--asm=func:entry")["lines"][0]["text"]

    # RVA and VA requests traverse VA-adjacent bytes, even if file offsets
    # run backwards. Byte pages stop at an actual missing address.
    for large in (False, True):
        fragments = [(BASE+0x1100+i, bytes([i])) for i in reversed(range(24))]
        fragments.insert(5, (BASE+0x1120, b"later"))
        src.write_bytes(dump([(BASE, "report.exe")], fragments, large=large))
        wanted = bytes(range(24))
        assert query("--bytes=rva:1100..1118", "--native-limit=24")["bytes"] == wanted.hex(" ")
        arg = f"--bytes=va:{BASE+0x1104:x}..va:{BASE+0x1118:x}"
        assert query(arg, "--native-limit=20")["bytes"] == wanted[4:].hex(" ")
        page = query("--bytes=1100", "--native-limit=5")
        got = bytes.fromhex(page["bytes"])
        while "next_address" in page:
            assert len(got) < len(wanted)
            page = query("--bytes="+page["next_address"], "--native-limit=5")
            got += bytes.fromhex(page["bytes"])
        assert got == wanted
        source = src.read_bytes()
        offset = len(source)-4
        assert query("--bytes=off:%x" % offset)["bytes"] == source[-4:].hex(" ")
        assert b"invalid byte range" in run("--bytes=1100..1122", code=3).stderr

        data = fixture(large=large, split=False)
        src.write_bytes(data)
        pair = query("--search=AB", "--region=.text")
        assert pair["needle"] == "AB" and pair["offset"] == data.index(b"\xc3 A")+2, pair
        assert query("--search=AB") == pair
        assert pair["at"] == "rva:0x1007" and pair["section"] == ".text", pair
        assert query("--bytes="+pair["at"], "--native-limit=2")["bytes"] == "41 42"
        assert query("--search=BA", "--region=.text")["offset"] == data.index(b"BA\xb8")
        whole, area, gone, more = session("search AB", "search region=.text AB", "search region=.rdata AB", "search AB")
        assert whole["hits"] == area["hits"] == more["hits"] and not gone["hits"], (whole, area, more)
        assert [x["offset"] for x in whole["hits"]] == [pair["offset"]]

        # Both encodings, ASCII overlap, and same-file records separated
        # by a real missing byte. Matches are ordered by memory address.
        payload = b"aaaaa|aa|" + "aa".encode("utf-16le") + b"|a"
        parts = [(BASE+0x1234+i, bytes([v])) for i, v in enumerate(payload)]
        parts.append((BASE+0x1234+len(payload)+1, b"a"))
        data = dump([(BASE, "report.exe")], parts[::-1], large=large)
        src.write_bytes(data)
        want = [(len(data)-1-i, enc) for i, enc in ((0, "ascii"), (2, "ascii"), (6, "ascii"), (9, "utf16le"))]
        narrow = list(map(json.loads, run("--json=v1", "--search=AA", "--search-ignore-case").stdout.splitlines()))
        assert [(h["offset"], h["encoding"]) for h in narrow] == want, narrow
        pages = session("search aa", "next", "next", "next", "next")
        assert [(h["offset"], h["encoding"]) for p in pages for h in p["hits"]] == want, pages
        assert not pages[-1]["hits"] and not pages[-1]["limited"]
        words = list(map(json.loads, run("--json=v1", "--search=aa", "--search=|a").stdout.splitlines()))
        assert [(h["offset"], h["encoding"]) for h in words if h["needle"] == "aa"] == want, words
        assert len([h for h in words if h["needle"] == "|a"]) >= 2

    # One of two hits straddles both the one MiB search block and
    # the underlying records. Reordered data must not leak to file scans.
    split = 1 << 20
    payload = b"x"*(split-2)+b"Paris..Paris"
    parts = [(BASE+split+1, payload[split+1:]), (BASE, payload[:split+1])]
    data = dump([(BASE, "report.exe")], parts)
    pack_into("<I", data, 32+2*12+4+8, len(payload))
    src.write_bytes(data)
    matches = list(map(json.loads, run("--json=v1", "--search=Paris").stdout.splitlines()))
    expected = [len(data)-3, len(data)-len(payload)+4]
    assert [h["offset"] for h in matches] == expected, matches
    pages = session("search Paris", "next", "next")
    assert [h["offset"] for p in pages for h in p["hits"]] == expected, pages
    assert query("--search=Paris", f"--region=0..{len(data):x}")["offset"] == expected[-1]
    src.write_bytes(fixture(header=False))
    assert "not captured" in query("--header")["missing"]
    assert b"not captured" in run("--explain=entry", "--detail=full", code=3).stderr
    assert query("--bytes=rva:1020")["bytes"] == "b8 2a 00 00 00 c3"
    assert query("--bytes=va:%x" % (BASE+0x1020))["bytes"] == "b8 2a 00 00 00 c3"
    assert b"not captured" in run("--bytes=entry", code=3).stderr
    assert query("--bytes=entry", "--module=totals.dll")["bytes"].startswith("b8 15")

    src.write_bytes(fixture(duplicate=True))
    assert b"ambiguous" in run("--module=\u5de5\u5177.exe", "--header", code=3).stderr
    assert [m["image_base"] for m in query("--header=modules")["items"]] == [BASE, SECOND]
    assert query("--module=0x%x" % SECOND, "--bytes=entry")["bytes"].startswith("b8 15")
    assert query(f"--bytes=va:{SECOND+0x1000:x}")["bytes"].startswith("b8 15")
    # Partially overlapping module extents have no unique owner.
    src.write_bytes(dump([(BASE, "one"), (BASE+0x2000, "two")],
                         [(BASE+0x2000, b"shared"), (BASE+0x4000, b"unique")]))
    assert b"ambiguous" in run(f"--bytes=va:{BASE+0x2000:x}", code=3).stderr
    assert query(f"--module=0x{BASE:x}", f"--bytes=va:{BASE+0x2000:x}")["bytes"] == b"shared".hex(" ")
    assert query(f"--bytes=va:{BASE+0x4000:x}")["bytes"] == b"unique".hex(" ")
    # A truncated last record can affect just one module. The earlier
    # captured bytes must stay usable and the short record must fail.
    src.write_bytes(fixture()[:-30])
    assert query("--header=modules")["modules"] == 2
    assert query("--header")["image_base"] == BASE
    run("--header", "--module=totals.dll", code=3)
    small = image()[:0x200]
    for buf in (b"MDMP", fixture()[:41], fixture()[:100], fixture()[:-550],
                dump([(BASE, "a")], [(BASE, small), (BASE+4, small)])):
        src.write_bytes(buf)
        p = run("--header", "--json=v1", code=3)
        assert not p.stdout and json.loads(p.stderr)["error"]["message"], p

    # A physical record can end inside a single instruction. Splitting
    # the main image must not change call, reference or origin queries.
    header = image()[:0x200]
    pack_into("<II", header, 0x98+240+16, 0, 0)
    seq = bytes.fromhex("4883ec28 b902000000 e812000000 4883c428 c3")
    seq += b"\xcc"*(32-len(seq)) + bytes.fromhex("8d410a c3")
    commands = ("asm entry", "asm entry..1013", "asm section:.text",
                "asm func:entry", "calls entry", "xref 1020", "origin 1009,rcx",
                "explain entry", "explain detail=full entry")
    src.write_bytes(dump([(BASE, "app.exe")], [(BASE, header), (BASE+0x1000, seq)]))
    reference = session(*commands, limit=64)
    assert "call" in reference[0]["lines"][2]["text"] and reference[5]["lines"][0]["rva"] == 0x1009
    for large in (True, False):
        for cuts in ((0, 11, len(seq)), range(len(seq)+1)):
            spans = [(BASE+0x1000+i, seq[i:j]) for i, j in zip(cuts, cuts[1:])]
            data = dump([(BASE, "app.exe")], [(BASE, header), *reversed(spans)], large=large)
            src.write_bytes(data)
            assert session(*commands, limit=64) == reference
            # The address of the first byte is a physical file offset.
            call = query("--asm=off:%x" % data.rindex(b"\xe8"), "--native-limit=1")
            assert call["lines"] == reference[0]["lines"][2:3], call
            page = query("--asm=section:.text", "--native-limit=2")
            got = list(page["lines"])
            while page["limited"]:
                assert len(got) < len(reference[2]["lines"])
                page = query("--asm="+page["next_address"], "--native-limit=2")
                got.extend(page["lines"])
            assert got == reference[2]["lines"]
        # The register producer was decoded from a physical record and
        # the indirect call from a refilled scratch window. Look back by
        # RVA without assuming preceding bytes exist in that buffer.
        indirect = bytes.fromhex("488d0519000000 ffd0 c3") + 22*b"\xcc" + b"\xc3"
        for cut in (15, 16, 21):
            src.write_bytes(dump([(BASE, "app.exe")], [(BASE, header),
                                 (BASE+0x1000+cut, indirect[cut:]),
                                 (BASE+0x1000, indirect[:cut])], large=large))
            refs, calls = session("xref 1020", "calls entry", limit=8)
            assert {"rva": 0x1007, "text": "indirect-call"} in refs["lines"], refs
            assert "+0x1020" in calls["lines"][0]["text"], calls
        # A single missing VA is a hard boundary even when the remaining
        # bytes happen to touch each other in the file.
        src.write_bytes(dump([(BASE, "app.exe")],
                             [(BASE, header), (BASE+0x1000, seq[:11]),
                              (BASE+0x100c, seq[12:])], large=large))
        asm, calls, refs = session("asm entry", "calls entry", "xref 1020", limit=64)
        assert len(asm["lines"]) == 2 and "truncated" in asm["scope"], asm
        assert not calls["lines"] and not refs["lines"], (calls, refs)
        run("--asm=entry..1013", code=3)

    # The exception directory itself can exceed a decode window. Put
    # the last instructions of a long NOP path on either side of a cache
    # boundary, then exercise the final runtime row by address and xref.
    count = 12288
    block = 1 << 16
    start = 0x1000
    text = bytearray(b"\x90" * (2*block))
    site = start+len(text)-2
    target = start+len(text)+16
    text[-2:] = b"\xe8\x0d"
    text += b"\0\0\0\xc3"+12*b"\xcc"
    text += bytes.fromhex("8d4103 c3") * count
    last = target+(count-1)*4
    rows = b"".join(pack("<III", at, at+4, 0) for at in range(target, last+1, 4))
    pdata = (start+len(text)+4095) & ~4095
    size = (pdata+len(rows)+4095) & ~4095
    head = image()[:0x200]
    pack_into("<I", head, 0x98+56, size)
    pack_into("<II", head, 0x98+136, pdata, len(rows))
    pack_into("<IIII", head, 0x98+240+8, len(text), start, 0, 0)
    pack_into("<IIII", head, 0x98+240+48, len(rows), pdata, 0, 0)
    data = dump([(BASE, "table.exe")], [(BASE, head), (BASE+pdata+7, rows[7:]),
                (BASE+start+13, text[13:]), (BASE+start, text[:13]), (BASE+pdata, rows[:7])])
    pack_into("<I", data, 32+2*12+4+8, size)
    src.write_bytes(data)
    tail, refs, call = session(f"asm linear:{last:x}", f"xref {target:x}", f"asm {site:x}", limit=8)
    assert [row["rva"] for row in tail["lines"]] == [last, last+3] and "runtime-function" in tail["scope"], tail
    assert refs["lines"] == [{"rva": site, "text": "call"}] and "decode stops" not in refs["scope"], refs
    assert "call" in call["lines"][0]["text"], call

    # A selection of many short records can fill an entire reply.
    # A keyword cannot match across adjacent file bytes with a VA gap.
    header = image()[:0x200]
    data = dump([(BASE, "slices.exe")], [(BASE, header)] + [
        (BASE+0x2000+6*i, b"tok") for i in range(37)])
    src.write_bytes(data)
    first, tail, again = session("search region=.rdata tok", "next", "search region=.rdata tok", limit=32)
    assert len(first["hits"]) == 32 and first["limited"] and not tail["limited"], (first, tail)
    assert first == again and first["partial"] and tail["partial"]
    expected = list(range(len(data)-111, len(data), 3))
    assert [h["offset"] for h in first["hits"] + tail["hits"]] == expected
    pages = session("search tok", *(["next"] * 36))
    assert [p["hits"][0]["offset"] for p in pages] == expected and not pages[-1]["limited"], pages
    miss, = session("search kt")
    assert not miss["hits"] and miss["partial"] and not miss["limited"], miss

    check_fragmented_search(src, session, run)

    # Memory64 offsets can be larger than 4 GiB even for tiny modules.
    from test_search_ranges import sparse
    huge = fixture()
    table, = unpack_from("<I", huge, 52)
    start, = unpack_from("<Q", huge, table+8)
    shift = (1 << 32) + 4096
    pack_into("<Q", huge, table+8, start+shift)
    with src.open("wb") as out:
        check_large = sparse(out)
        if check_large:
            out.write(huge[:start])
            out.seek(start+shift)
            out.write(huge[start:])
    if check_large:
        assert query("--bytes=1020")["bytes"] == "b8 2a 00 00 00 c3"
        assert query("--search=print")["offset"] == shift+huge.index(b"print")
        assert "42" in str(query("--explain=1020", "--detail=full"))

    # Both partly truncated bytes and virtual tails must be marked on
    # positive and empty results. Ordinary zero bytes remain searchable.
    for truncate in (False, True):
        data = image()
        if truncate:
            data = data[:0x410]
        else:
            pack_into("<I", data, 0x98+240+40+16, 16)
        src.write_bytes(data)
        found, missing = session("search region=.rdata hello", "search region=.rdata invoice")
        assert found["hits"] and found.get("partial") and missing.get("partial") and not missing["hits"]
        assert b"partial" in run("--search=hello", "--region=.rdata").stderr
        assert b"partial" in run("--search=invoice", "--region=.rdata", code=1).stderr

    src.write_bytes(image())
    assert b"minidump" in run("--asm=entry", "--module=x", code=3).stderr
    assert query("--search=hello", "--region=.rdata")["offset"] == 0x400
    assert query("--search=hello", "--region=400..405")["offset"] == 0x400
    run("--search=hello", "--region=400..404", code=1)
    run("--search=hello", "--region=.text", code=1)
    run("--region=.rdata", code=2)


def check_fragmented_search(src, session, run):
    # Reverse the backing pages of a section with no on-disk content.
    # Compare addresses through a worker boundary, the end of one batch,
    # a missing page and the unaligned start of a wide string.
    mib, step, page = 1 << 20, 256 << 10, 4096
    size, hole = 20 * mib, 8 * mib
    header = image()[:0x200]
    image_size = 0x2000+size+page
    pack_into("<I", header, 0x98+56, image_size)
    pack_into("<IIII", header, 0x98+240+40+8, size, 0x2000, 0, 0)
    data = bytearray(size)
    tag = "balance-order"
    marks = ((29, False), (mib+step-3, True), (4*mib-1, False), (17*mib+page-5, True),
             (19*mib+31, False), (size-len(tag), False))
    for pos, wide in marks:
        word = tag.encode("utf-16le" if wide else "ascii")
        data[pos:pos+len(word)] = word
    data[hole-4:hole] = b"skip"
    data[hole+page:hole+page+4] = b"-gap"
    context = b"warehouse pick-list-17"
    data[5*mib-10:5*mib-10+len(context)] = context
    # Cross a module filter boundary and a selection chunk boundary. The
    # unaligned header and the missing page translate these differently.
    label = "\u7d22\u5f15\u5e93"
    positions = [(10*mib+page-len(header)-2, "utf-8"), (18*mib+page-1, "utf-16le")]
    for pos, encoding in positions:
        word = label.encode(encoding)
        data[pos:pos+len(word)] = word
    # After a hole, translate a worker bound back through multiple file
    # records. The first word starts just before a 64 KiB filter boundary.
    detail = "月度合计"
    detail_marks = [(11*mib+page+(64 << 10)-len(header)-2, "utf-8"),
                    (15*mib+page+(128 << 10)-len(header)+1, "utf-16le")]
    for pos, encoding in detail_marks:
        word = detail.encode(encoding)
        data[pos:pos+len(word)] = word
    pages = list(reversed([i for i in range(0, size, page) if i != hole]))
    payload = dump([(BASE, "journal.exe")], [(BASE, header), (BASE+0x2000+size, b"-outside")] + [
        (BASE+0x2000+i, data[i:i+page]) for i in pages])
    pack_into("<I", payload, 32+24+4+8, image_size)
    src.write_bytes(payload)
    offsets = {pos: len(payload)-(len(pages)-i)*page for i, pos in enumerate(pages)}
    want = [(offsets[pos-pos%page]+pos%page, "utf16le" if wide else "ascii") for pos, wide in marks]
    command = "search region=.rdata "+tag
    warmup = ["search region=.rdata absent-%d" % i for i in range(3)]
    follow = ["next"]*len(marks)
    rows = iter(session(*warmup, command, "search region=.missing x", *follow,
                        "search region=.rdata skip-gap", command, *follow))
    for _ in warmup:
        missing = next(rows)
        assert not missing["hits"] and missing["partial"], missing
    first = next(rows)
    assert "error" in next(rows)
    interrupted = [first] + [next(rows) for _ in follow]
    assert not next(rows)["hits"]
    for result in (interrupted, list(rows)):
        assert all(row["partial"] for row in result) and not result[-1]["limited"], result
        assert [(h["offset"], h["encoding"]) for row in result for h in row["hits"]] == want, result
    # A partial block at the section edge cannot rule out a cross-section
    # match. A raw byte selection must not inherit any stitched evidence.
    suffix = tag+"-outside"
    repeated = ["search region=.rdata "+label+str(i) for i in range(4)]
    edge, whole, raw, missing, *both = session(
        *warmup, "search region=.rdata "+suffix, "search "+suffix,
        f"search region=0..{len(payload):x} "+suffix, "search skip-gap", *repeated,
        "search "+label, "next", "search region=.rdata "+label, "next")[len(warmup):]
    assert not edge["hits"] and not raw["hits"] and not missing["hits"]
    assert [h["offset"] for h in whole["hits"]] == [want[-1][0]], whole
    assert not any(row["hits"] for row in both[:len(repeated)])
    actual = [(h["offset"], h["encoding"]) for row in both[len(repeated):] for h in row["hits"]]
    assert actual == [(offsets[pos-pos%page]+pos%page, enc.replace("-", "")) for pos, enc in positions]*2, actual
    check = session(*repeated, "search region=.rdata "+detail, "next", "next")[len(repeated):]
    assert [(h["offset"], h["encoding"]) for row in check for h in row["hits"]] == [
        (offsets[pos-pos%page]+pos%page, enc.replace("-", "")) for pos, enc in detail_marks], check
    batch = run("--search="+tag, "--search=skip-gap", "--region=.rdata", "--json=v1", "--gpu=off")
    assert [(h["offset"], h["encoding"]) for h in map(json.loads, batch.stdout.splitlines())] == want
    words = [tag, "skip-gap", "pick-list-17", "pick-list", "missing", "overdue", "pending", "cancelled"]
    batch = run(*["--search="+w for w in words], "--region=.rdata", "--json=v1")
    matches = list(map(json.loads, batch.stdout.splitlines()))
    assert [(h["offset"], h["encoding"]) for h in matches if h["needle"] == tag] == want
    picked = [h for h in matches if h["needle"] != tag]
    assert [h["needle"] for h in picked] == words[2:4] and all(
        h["offset"] == offsets[5*mib] and context.decode() in h["context"] for h in picked), picked

    # Split the same captured pages into three PE sections. Swap among
    # all three plans, a module scan, and a physical file interval.
    header_at = unpack_from("<Q", payload, unpack_from("<I", payload, 52)[0]+8)[0]
    pack_into("<H", payload, header_at+0x86, 3)
    pack_into("<I", payload, header_at+0x98+16, 0x2000)
    for i, (name, start, span) in enumerate(((b".text", 0, 6), (b".rdata", 6, 6), (b".data", 12, 8))):
        pack_into("<8sIIIIIIHHI", payload, header_at+0x98+240+i*40, name, span*mib, 0x2000+start*mib,
                  0, 0, 0, 0, 0, 0, 0x60000020 if not i else 0x40000040)
    start = offsets[6*mib-page]+page-4
    payload[start:start+4] = b"July"
    second = offsets[6*mib]
    payload[second:second+6] = b"-total"
    src.write_bytes(payload)
    areas = session("search region=.text "+tag, "search region=.rdata "+label, "search region=.data "+label,
                    "search July-total", "search region=0..4 MDMP", "search region=.text July-total",
                    "search region=.rdata July-total", "search region=.data "+tag, "search region=.unknown z",
                    "next", "search region=.text "+tag)
    assert "error" in areas[8] and areas[1]["partial"] and not areas[2].get("partial")
    assert not areas[5]["hits"] and not areas[6]["hits"]
    points = [offsets[pos-pos%page]+pos%page for pos, _ in positions]
    assert [h["offset"] for row in areas for h in row.get("hits", [])] == [
        want[0][0], *points, start, 0, want[3][0], want[4][0], want[0][0]], areas
    # The two sections both miss. Reuse those results only where they
    # cannot conceal a start spanning the section edge in the module.
    turns = ["search region=.text July-total", "search region=.rdata July-total",
             "search July-total", "next", "search region=0..4 MDMP"]
    replies = session(*(turns*2))
    assert replies[:len(turns)] == replies[len(turns):], replies
    assert [[h["offset"] for h in r["hits"]] for r in replies[:len(turns)]] == [
        [], [], [start], [], [0]], replies

    # A short selection takes the serial path. Keep the context just
    # before the 1 MiB window, even if the match spans two physical runs.
    cut = mib+4
    data[mib-10:mib-10+len(context)] = context
    short = dump([(BASE, "short.exe")], [(BASE, header), (BASE+0x2000+cut, data[cut:2*mib]),
                                        (BASE+0x2000, data[:cut])])
    pack_into("<I", short, 32+24+4+8, image_size)
    src.write_bytes(short)
    picked = json.loads(run("--search=pick-list-17", "--region=.rdata", "--json=v1", "--gpu=off").stdout)
    assert picked["offset"] == len(short)-4 and context.decode() in picked["context"], picked

    # One short page per record with holes in between. After a hit the
    # foreground must not sweep the rest of the image to fill one reply.
    pieces = dump([(BASE, "pages.exe")], [(BASE, header)] + [
        (BASE+0x2000+2*i, b"q\0"+bytes(page-2) if i in (0, 5*mib) else bytes(page))
        for i in range(0, 6*mib, page)])
    pack_into("<I", pieces, 32+24+4+8, image_size)
    src.write_bytes(pieces)
    first, second, end = session("search region=.rdata q", "next", "next", limit=8)
    assert first["limited"] and not second["limited"] and not end["limited"], (first, second, end)
    for row, delta in ((first, 0), (second, 5*mib)):
        assert [h["offset"] for h in row["hits"]] == [len(pieces)-6*mib+delta]*2
        assert [h["encoding"] for h in row["hits"]] == ["ascii", "utf16le"]

    # A file offset can be ambiguous outside the selected section.
    # Do not label such a search result as an unambiguous string address.
    alias = dump([(BASE, "overlap.exe")], [(BASE, image()[:0x200]), (BASE+0x1000, b"xx"),
                                         (BASE+0x2002, b"CD"), (BASE+0x2000, b"AB")], large=False)
    records = unpack_from("<I", alias, 52)[0]+4
    pack_into("<I", alias, records+16+12, len(alias)-2)
    src.write_bytes(alias)
    reply = json.loads(run("--session=full", "--gpu=off", data=b"search region=.rdata ABCD\n").stdout)
    assert reply["hits"][0]["at"].startswith("off:"), reply


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] runtime module mapping and selected searches")
