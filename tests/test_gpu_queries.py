"""Exercise session search, batched disassembly and reverse CFG queries through the CLI."""

import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

from test_native_query import image, program
from test_runtime_image import BASE, dump


def check_capture_batches(run, mode, tmp):
    # Separate virtual runs, with an unrelated heap record among them.
    # Two real words span upload boundaries but never cross a virtual gap.
    count, page, mib = 1536, 4099, 1 << 20
    extent = 0x2000+count*8192
    header = image()[:0x200]
    struct.pack_into("<I", header, 0x98+56, extent)
    struct.pack_into("<IIII", header, 0x98+240+40+8, extent-0x2000, 0x2000, 0, 0)
    data = bytearray(b"." * (count*page))
    data[page-4:page+4] = b"skip-gap"
    positions = [(mib-5, "ascii"), (5*mib-7, "utf-16le")]
    label = "invoice-note"
    for pos, encoding in positions:
        raw = label.encode(encoding)
        data[pos:pos+len(raw)] = raw
    # A clipped upload needs the bytes following its last candidate. The
    # second real occurrence begins in a different, distant filter block.
    extra = "service-hours"
    near, far = 2*mib-len(header)-3, 4*mib-len(header)+1
    for pos, encoding in [(near, "ascii"), (far, "utf-16le"), (768*page-3, "ascii")]:
        raw = extra.encode(encoding)
        data[pos:pos+len(raw)] = raw
    entries = [(BASE+0x2000+i*8192, data[i*page:(i+1)*page]) for i in range(count)]
    entries.insert(512, (0x2000, label.encode()))
    payload = dump([(BASE, "bill.exe")], [(BASE, header), *entries])
    struct.pack_into("<I", payload, 32+24+4+8, extent)
    path = tmp / "bill.dmp"
    path.write_bytes(payload)
    first = len(payload)-len(data)-len(label)
    rows, trace = run(path, "search-in .rdata skip-gap\nsearch-in .rdata invoice-note\n"
                      "search-next\nsearch-next\nsearch-in .rdata .\nsearch-next\n", "--native-limit=1")
    assert not rows[0]["hits"] and not rows[3]["hits"] and not rows[3]["limited"], rows
    assert [(h["offset"], h["encoding"]) for row in rows[1:3] for h in row["hits"]] == [
        (first+mib-5, "ascii"), (first+5*mib-7+len(label), "utf16le")], rows
    # The dense window exceeds the device hit buffer and is replayed once.
    assert [row["hits"][0]["offset"] for row in rows[4:]] == [first, first+1], rows
    if mode == "on":
        assert 0 < int(re.search(r"\bsearch=(\d+)", trace)[1]) < 32, trace
    prep = "".join(f"search-in .rdata missing-card-{i}\n" for i in range(4))
    rows, _ = run(path, prep+f"search-in .rdata {extra}\nsearch-next\nsearch-next\n", "--native-limit=1")
    assert [(h["offset"], h["encoding"]) for row in rows for h in row["hits"]] == [
        (first+near, "ascii"), (first+far+len(label), "utf16le")], rows
    assert not rows[-1]["limited"] and not rows[-1]["hits"], rows


def check(exe, mode, tmp):
    env = dict(os.environ, DFA_GPU_TRACE="1", DFA_CACHE=str(tmp / "cache"))

    def run(path, commands, *flags, gpu=mode):
        proc = subprocess.run(
            [exe, path, "--session", "--gpu=" + gpu, *flags],
            input=commands.encode(),
            env=env,
            capture_output=True,
            timeout=90,
        )
        if proc.returncode:
            if gpu == "on" and b"no OpenCL 1.2 GPU driver available" in proc.stderr:
                raise SystemExit(77)
            raise AssertionError(proc.stderr)
        return [
            json.loads(row) for row in proc.stdout.splitlines()
        ], proc.stderr.decode(errors="replace")

    tiny = tmp / "mixed.exe"
    tiny.write_bytes(image())
    cmds = "search-in .rdata hello\nsearch-in 400..405 hello\nsearch-in 400..404 hello\nsearch-in bad hello\n"
    rows, trace = run(tiny, cmds)
    assert (
        rows[0]
        == rows[1]
        == {"hits": [{"offset": 1024, "encoding": "ascii", "at": "str:0x400"}], "limited": False}
    )
    assert rows[2]["hits"] == [] and "error" in rows[3]
    if mode == "on":
        assert re.search(r"search=[1-9]", trace), trace
        first, first_trace = run(tiny, "search-in .rdata hello\n", gpu="auto")
        assert first == rows[:1] and "dfa GPU" not in first_trace, first_trace
    else:
        assert "dfa GPU" not in trace, trace
    check_capture_batches(run, mode, tmp)

    # GPU traversal can keep ordinary direct calls. Only a proven nonreturning
    # callee removes the caller's fall-through, including in import-free PEs.
    n=64
    body=bytes.fromhex("e8 00000000 b8 09000000 c3")
    blob,starts=program([body]*n+[b"\xc3",bytes.fromhex("b9 03000000 cd29")])
    for i,ip in enumerate(starts[:n]):
        struct.pack_into("<i",blob,0x200+ip-0x1000+1,starts[n+(i%2)]-(ip+5))
    dispatch=tmp/"fail-calls.exe"
    dispatch.write_bytes(blob)
    batch,trace=run(dispatch,"function-asm "+",".join(hex(ip) for ip in starts[:n])+" 8\n")
    for i,item in enumerate(batch[0]["functions"]):
        ip=starts[i]
        assert [r["rva"] for r in item["answer"]["lines"]]==([ip] if i%2 else [ip,ip+5,ip+10])
    if mode=="on":
        done=re.search(r"\bfunctions=(\d+)",trace)
        assert done and 0<int(done[1])<=n//2,trace

    # Narrow and wide hits at the same position have different exclusive
    # ends. A partially consumed outer search already proves its first MiB.
    slices = tmp / "nested.bin"
    data = bytearray(b"."*((2<<20)+32))
    data[63:65]=data[(2<<20)+1:(2<<20)+3]=b"X\0"
    slices.write_bytes(data)
    outer, before = run(slices,"search X\n","--native-limit=5")
    rows, after = run(slices,"search X\nsearch-in 3f..40 X\nsearch-in 41..100000 X\n"
                             "search-in 10..41 X\nsearch-next\n","--native-limit=5")
    assert rows[0]==outer[0] and rows[0]["limited"]
    hits=[{"offset":63,"encoding":k} for k in ("ascii","utf16le")]
    assert rows[1:]==[{"hits":hits[:1],"limited":False},{"hits":[],"limited":False},
                      {"hits":hits,"limited":False},{"hits":[],"limited":False}]
    if mode=="on":
        assert re.search(r"\bsearch=(\d+)",before)[1]==re.search(r"\bsearch=(\d+)",after)[1]

    # Reopening a common search must keep it live while one-off scopes fill the cache.
    missing = "search absent-from-entire-file\n"
    ranges = [f"search-in {i:x}..{i + 1:x} local-{i}\n" for i in range(70)]
    cold, cold_trace = run(tiny, missing + "".join(ranges))
    interleaved = "".join(cmd + (missing if i % 5 == 4 else "") for i, cmd in enumerate(ranges))
    hot, hot_trace = run(tiny, missing + interleaved)
    miss = {"hits": [], "limited": False}
    assert cold == [miss] * 71 and hot == [miss] * 85
    if mode == "on":
        launches = r"\bsearch=(\d+)"
        baseline = re.search(launches, cold_trace)
        replay = re.search(launches, hot_trace)
        assert baseline and replay and int(baseline[1]) > 0 and replay[1] == baseline[1], (cold_trace, hot_trace)

    # The saved filter selects candidate starts. Matches can cross the block
    # edge, but must fit in the requested view. Compare every pagination flag.
    indexed = tmp / "catalog.bin"
    block = 256 << 10
    entries = bytearray(b"." * (80 * block + 31))
    word = "aB目录Mark"
    utf8, wide = word.encode(), word.encode("utf-16le")
    first, second = 32 * block - 2, 69 * block + 3
    entries[first:first + len(utf8)] = utf8
    entries[second:second + len(wide)] = wide
    long_word = "long-index-prefix-" + "0123456789" * 29
    third = 44 * block - 81
    entries[third:third + len(long_word)] = long_word.encode()
    view = 129
    q_positions = [view + (128 << 10) + distance for distance in
                   ((512 << 10) - 1, (1 << 20) - 1, (9 << 20) + 9, (18 << 20) + 77)]
    for at in q_positions:
        entries[at:at + 2] = b"Q\0"
    seam = "prefix seam"
    seam_hits = [((1 << 20) - 4, "ascii"), ((17 << 20) - 3, "utf16le"),
                 ((17 << 20) + (512 << 10) - 7, "ascii"), (len(entries) - len(seam), "ascii")]
    for at, encoding in seam_hits:
        value = seam.encode("utf-16le" if encoding == "utf16le" else "ascii")
        entries[at:at + len(value)] = value
    indexed.write_bytes(entries)
    # Each interval owns starts, including hits straddling a device prefix
    # or a worker claim. Changing the word can reuse the same device prefixes.
    seam_commands = "search prefix seam\n" + "search-next\n" * 3 + "search unrelated-marker\n"
    seam_pages, seam_trace = run(indexed, seam_commands)
    assert [(hit["offset"], hit["encoding"]) for row in seam_pages for hit in row["hits"]] == seam_hits
    assert [row["limited"] for row in seam_pages] == [True, True, True, False, False]
    if mode == "on":
        transferred = int(re.search(r"\bupload=(\d+)", seam_trace)[1])
        assert 0 < transferred < len(entries) // 2, seam_trace

    # A repeated header and suffix agree with the entire file. The one
    # different letter must select both encodings, including a split start.
    periodic = tmp / "record.bin"
    record = "ab"*252 + "aa" + "ab"*3
    contents = bytearray(b"AB" * (1 << 20))
    expected = [((1 << 18)-23, "ascii"), ((1 << 20)-71, "utf16le")]
    for at, encoding in expected:
        payload = record.upper().encode("utf-16le" if encoding=="utf16le" else "ascii")
        contents[at:at+len(payload)] = payload
    periodic.write_bytes(contents)
    rows, _ = run(periodic, f"search {record}\nsearch-next\nsearch-next\n", "--search-ignore-case")
    assert [(h["offset"],h["encoding"]) for page in rows for h in page["hits"]]==expected,rows

    # Several windows have the same sampled bytes. A difference inside the
    # window or in the next window's halo must survive negative-result reuse.
    repeated = tmp / "repeated.bin"
    tile = 16 << 20
    with repeated.open("wb") as stream:
        chunk = b"." * (1 << 20)
        for _ in range(6 * 16):
            stream.write(chunk)
        stream.write(b"." * 300)
        for i in range(1, 6):
            stream.seek(i * tile - 3)
            stream.write(b"bus")
        stream.seek(3 * tile + 5181)
        stream.write(b"bus-route")
        stream.seek(5 * tile)
        stream.write(b"-route")
    rows, _ = run(repeated, "search first-miss\nsearch bus-route\nsearch-next\nsearch-next\n")
    assert [row["hits"] for row in rows] == [[], [{"offset": 3 * tile + 5181, "encoding": "ascii"}],
                                             [{"offset": 5 * tile - 3, "encoding": "ascii"}], []]
    # After learning an index, a large candidate run can begin inside a tile.
    # The GPU prefix and host tail must agree at an unaligned search start,
    # including a hit whose bytes straddle the split and later resumed pages.
    selection = tmp / "selection.bin"
    expected = []
    with selection.open("wb") as stream:
        for _ in range(36):
            stream.write(chunk)
        for i in range(9, 47):
            at = i * block + (block - 5 if i % 4 == 0 else 37)
            wide_hit = i % 3 == 0
            stream.seek(at)
            stream.write("Shipping-label".encode("utf-16le" if wide_hit else "ascii"))
            expected.append({"offset": at, "encoding": "utf16le" if wide_hit else "ascii"})
    cmds = ("search learn-catalog\nsearch Shipping-label\n" + "search-next\n" * (len(expected)-1) +
            f"search-in {9*block+40:x}..{45*block:x} Shipping-label\n")
    selected, _ = run(selection, cmds, "--native-limit=1")
    assert selected[0]["hits"] == [] and selected[-1]["hits"] == expected[1:2], selected
    assert [r["hits"] for r in selected[1:-1]] == [[hit] for hit in expected], selected
    # Disjoint scan blocks can finish out of order. Check tied encodings,
    # pagination and a final narrow match that ends at the view boundary.
    scoped = f"search-in {view:x}..{q_positions[-1] + 1:x} Q\n" + "search-next\n" * 3
    pages, _ = run(indexed, scoped, gpu="off")
    assert [hit for page in pages for hit in page["hits"]] == [
        {"offset": at, "encoding": encoding}
        for at in q_positions for encoding in (("ascii",) if at == q_positions[-1] else ("ascii", "utf16le"))
    ]
    assert [len(page["hits"]) for page in pages] == [2, 2, 2, 1]
    assert [page["limited"] for page in pages] == [True, True, True, False]
    assert run(indexed, scoped)[0] == pages
    first_page, first_trace = run(indexed, "search Q\n")
    assert first_page == pages[:1]
    if mode == "on":
        assert re.search(r"\bsearch=1\b", first_trace), first_trace
    lower_q = f"search-in {view:x}..{q_positions[-1] + 1:x} q\n"
    cycle = scoped + lower_q
    one, once_trace = run(indexed, cycle)
    twice, twice_trace = run(indexed, cycle * 2)
    assert one == pages + [{"hits": [], "limited": False}] and twice == one * 2
    if mode == "on":
        counters = r"\b(?:search|upload)=(\d+)"
        assert re.findall(counters, twice_trace) == re.findall(counters, once_trace)
    first_q = scoped.splitlines()[0] + "\n"
    partial, _ = run(indexed, first_q + lower_q + first_q + "search-next\n", "--native-limit=1")
    assert partial[0] == partial[2] and partial[2]["hits"] + partial[3]["hits"] == pages[0]["hits"]
    end = second + len(wide)
    cmds = (f"search {word.lower()}\nsearch-next\nsearch-next\n"
            f"search-in {first + 1:x}..{end:x} {word.lower()}\n"
            f"search-in {first + 1:x}..{end - 1:x} {word.lower()}\n"
            f"search {long_word}\nsearch no-such-literal\n")
    flags = ("--native-limit=1", "--search-ignore-case")
    golden, _ = run(indexed, cmds, *flags, gpu="off")
    assert [r["hits"] for r in golden] == [
        [{"offset": first, "encoding": "utf8"}], [{"offset": second, "encoding": "utf16le"}], [],
        [{"offset": second, "encoding": "utf16le"}], [], [{"offset": third, "encoding": "ascii"}], [],
    ]
    built = subprocess.run([exe, indexed, "--search=" + word, "--search-index", "--json", "--gpu=" + mode],
                           capture_output=True, check=True, env=env, timeout=60)
    assert [json.loads(row)["offset"] for row in built.stdout.splitlines()] == [first, second]
    if mode == "on":
        assert re.search(rb"\bsearch=[1-9]", built.stderr), built.stderr
    actual, trace = run(indexed, cmds, *flags)
    assert actual == golden
    assert run(indexed, scoped)[0] == pages
    if mode == "on" and list((tmp / "cache").rglob("*.qix")):
        upload = re.search(r"\bupload=(\d+)", trace)
        assert upload and 0 < int(upload[1]) < len(entries) // 2, trace

    sparse = tmp / "sparse.bin"
    sparse.touch()
    sparse_ok = os.name != "nt"
    if os.name == "nt" and shutil.which("fsutil"):
        sparse_ok = (
            subprocess.run(
                ["fsutil", "sparse", "setflag", sparse], capture_output=True
            ).returncode
            == 0
        )
    if sparse_ok and sys.maxsize > 2**32:
        near = (40 << 30) + 79
        start = 113
        extent = 5 << 30
        a = start + extent + (1 << 20) - 2
        b = start + extent + (2 << 20) + 17
        word = "Win字Tag"
        with sparse.open("r+b") as stream:
            stream.seek(extent)
            stream.write(b"." * (3 << 20))
            for at, encoding in ((a, "utf-8"), (b, "utf-16le")):
                stream.seek(at)
                stream.write(word.encode(encoding))
            stream.seek(near)
            stream.write(b"end-marker")
        sparse_rows, _ = run(
            sparse,
            f"search end-marker\nsearch-in {near - 10:x}..{near + 10:x} end-marker\n",
        )
        assert (
            sparse_rows[0]
            == sparse_rows[1]
            == {"hits": [{"offset": near, "encoding": "ascii"}], "limited": False}
        )
        pages, _ = run(sparse, f"search-in {start:x}..{near:x} {word}\nsearch-next\nsearch-next\n",
                       "--native-limit=1", gpu="off")
        assert [page["hits"] for page in pages] == [
            [{"offset": a, "encoding": "utf8"}], [{"offset": b, "encoding": "utf16le"}], [],
        ]
        # Packed sparse windows must preserve the original locations, real
        # neighbour bytes and order even for hits straddling allocation edges.
        shards=tmp/"records.bin"
        shards.touch()
        if os.name=="nt":
            subprocess.run(["fsutil","sparse","setflag",shards],capture_output=True,check=True)
        with shards.open("wb") as stream:
            for i in range(128):
                stream.seek((3*i+1)<<16)
                stream.write(b"\x01B\0" if i in (2,67) else b"record.")
            stream.write(b"end-marker")
        def matched(gpu):
            result=subprocess.run([exe,shards,"--search=ĀB","--search=end-marker","--json","--gpu="+gpu],
                                  env=env,check=True,capture_output=True,timeout=30)
            return [json.loads(row) for row in result.stdout.splitlines()]
        got=matched(mode)
        assert [row["offset"] for row in got]==[(7<<16)-1,(202<<16)-1,(382<<16)+7],got
        if mode=="on":assert got==matched("off")

    raw = tmp / "search data"
    boundary = 16 << 20
    text = "词 Ab😀"
    utf8, wide = text.encode(), text.encode("utf-16le")
    data = bytearray(boundary + 4096)
    data[boundary - 3 : boundary - 3 + len(wide)] = wide
    data[boundary + 101 : boundary + 101 + len(utf8)] = utf8
    data[123:126] = b"AA\0"
    data[312 : 312 + 8000] = b"a" * 8000
    raw.write_bytes(data)
    # The first match straddles a logical page and a device tile. The second
    # page can only contain the later hit. Rejecting a bad range keeps the cursor.
    commands = f"search {text.lower()}\nsearch-in bad other\nsearch-next\nsearch-next\n"
    pages, _ = run(raw, commands, "--search-ignore-case")
    assert pages[0] == {"hits": [{"offset": boundary - 3, "encoding": "utf16le"}], "limited": True}
    assert "error" in pages[1]
    assert pages[2] == {"hits": [{"offset": boundary + 101, "encoding": "utf8"}], "limited": False}
    assert pages[3] == {"hits": [], "limited": False}
    # Three words, two encodings, case folding, overlapping candidates and a
    # hit spanning both the host I/O window and the 16 MiB resident-tile edge.
    flags = [
        "--search=" + text.lower(),
        "--search=AA",
        "--search=aaa",
        "--search-ignore-case",
        "--json",
    ]
    for extra in ([], ["--search-limit=9"], ["--search=a", "--search-limit=15"]):

        def search_output(selected):
            return subprocess.check_output(
                [exe, raw, *flags, *extra, "--gpu=" + selected], timeout=60
            )

        assert search_output(mode) == search_output("off")
    commands = f"search {text.lower()}\nsearch-next\nsearch aaa\nsearch-next\nsearch-in 7c..7e a\nsearch-next\n"
    rows, _ = run(raw, commands, "--native-limit=1", "--search-ignore-case")
    assert [r["hits"][0] for r in rows[:2]] == [
        {"offset": boundary - 3, "encoding": "utf16le"},
        {"offset": boundary + 101, "encoding": "utf8"},
    ]
    assert [r["hits"][0]["offset"] for r in rows[2:4]] == [312, 315]
    assert [r["hits"][0] for r in rows[4:]] == [
        {"offset": 124, "encoding": "ascii"},
        {"offset": 124, "encoding": "utf16le"},
    ]
    # A bad scope change must leave the current result and its cursor intact.
    # Overlapping positive queries use each range's own nonoverlapping starts.
    calls = ("search aaa\nsearch-in 0..100 \nsearch-next\n"
             "search-in 139..13c aaa\nsearch-in 138..13b aaa\nsearch aaa\n"
             "search never-in-this-file\nsearch-in 0..100 never-in-this-file\nsearch-next\n")
    rows, _ = run(raw, calls, "--native-limit=1", "--search-ignore-case")
    assert "error" in rows[1] and rows[2]["hits"][0]["offset"]==315, rows
    assert [rows[i]["hits"][0]["offset"] for i in (0,3,4,5)]==[312,313,312,312], rows
    assert all(page["hits"]==[] and not page["limited"] for page in rows[6:]), rows
    # Ignore-case folds ASCII characters only, including when a non-ASCII UTF-16
    # code unit contains an ASCII-looking low byte. Long words also cross the usual tile halo.
    control = "Ł" * 150
    raw.write_bytes(("š" * 150 + control).encode("utf-16le"))
    rows, _ = run(raw, "search " + control + "\n", "--search-ignore-case")
    assert rows[0]["hits"] == [{"offset": 300, "encoding": "utf16le"}]

    # Many starts pass the prefix and tail. A distinguishing interior byte
    # still has to match, including when the long word crosses a page edge.
    needle = "a" * 267 + "z" + "a" * 31
    decoys = bytearray(b"A" * (3 << 20))
    at = (1 << 20) - 19
    decoys[at:at + len(needle)] = needle.upper().encode()
    raw.write_bytes(decoys)
    rows, _ = run(raw, "search " + needle + "\nsearch-next\n", "--search-ignore-case")
    assert rows == [{"hits": [{"offset": at, "encoding": "ascii"}], "limited": True},
                    {"hits": [], "limited": False}]
    # Many terms have the same prefix and differ only after both encodings'
    # prefix windows. One-byte queries share a start with a longer match and
    # can still match the very last byte.
    words=[f"archive record identifier {i:04d} complete" for i in range(24)]
    selected=words[17]
    mixed=bytearray(b"." * ((1<<20)+1024))
    narrow=selected.upper().encode()
    wide=selected.upper().encode("utf-16le")
    mixed[40:40+len(narrow)]=narrow
    at=(1<<20)-13
    mixed[at:at+len(wide)]=wide
    mixed[-1]=ord("~")
    raw.write_bytes(mixed)
    flags=["--search="+w for w in [*words,"A","~"]]
    proc=subprocess.check_output([exe,raw,*flags,"--search-ignore-case","--json","--gpu="+mode],timeout=60)
    rows=[(r["offset"],r["needle"],r["encoding"]) for r in map(json.loads,proc.splitlines())]
    assert [r for r in rows if r[1]!="A"]==[(40,selected,"ascii"),(at,selected,"utf16le"),(len(mixed)-1,"~","ascii")],rows
    assert [r[1:] for r in rows if r[0]==at]==[(selected,"utf16le"),("A","ascii"),("A","utf16le")],rows
    raw.write_bytes(b"a" * 20000)
    dense, _ = run(raw, "search a\nsearch-next\n", "--native-limit=4096")
    assert [hit["offset"] for page in dense for hit in page["hits"]] == list(
        range(8192)
    )
    raw.write_bytes(b"." * 17 + b"a" * 300)
    dense_cycle = "search a\nsearch-next\nsearch q\n"
    twice, _ = run(raw, dense_cycle * 2, "--native-limit=256")
    assert twice[:3] == twice[3:]
    assert [h["offset"] for page in twice[:2] for h in page["hits"]] == list(range(17, 317))
    raw.write_bytes(b"a" * 20000)
    legacy = subprocess.run(
        [exe, raw, "--search=a", "--search-limit=30", "--json", "--gpu=" + mode],
        capture_output=True,
        check=True,
    )
    assert [json.loads(row)["offset"] for row in legacy.stdout.splitlines()] == list(
        range(30)
    )

    # Exercise both sides of the inline readback, including tie ordering
    # between terms and data returned by a second read from the same tile.
    counts = (7, 8, 9, 23)
    for count in counts:
        raw.write_bytes(b"word|WORD|" * count)
        command = "search word\n"
        result, _ = run(raw, command)
        assert result == run(raw, command, gpu="off")[0]
        flags = ("--search=word", "--search=WORD", "--search=absent", "--json")
        output = subprocess.check_output([exe, raw, *flags, "--gpu=" + mode])
        reference = subprocess.check_output([exe, raw, *flags, "--gpu=off"])
        assert output == reference and len(output.splitlines()) == 2 * count

    code = tmp / "functions.exe"
    rand = random.Random(1003)
    body = bytes.fromhex
    bodies = [
        body("85 c0 74 03 31 c0 c3 b8 01000000 c3"),
        body("31 c9 ff c1 75 fc c3"),
        body("eb ff c3"),
        body("ff e0"),
        body("48 8b"),
        body("0f 0b"),
        body("f3 0f 1e fa c3"),
        body("eb 00 c3"),
        body("90 0f"),
        b"\x90" * 4200 + b"\xc3",
        body("e8 1f000000 90 c3"),
    ]
    # Both surviving edges reach the join. Neither decision distinguishes that target.
    bodies.append(body("85 c0 74 03 90 eb 01 90 c3"))
    ops = [
        body(x)
        for x in (
            "90",
            "0f 1f 00",
            "48 89 e5",
            "48 8b 44 24 08",
            "48 83 c0 03",
            "45 31 c1",
            "48 8d 0d 01000000",
            "66 90",
            "f3 0f 10 c1",
            "48 c7 c0 0a000000",
        )
    ]
    bodies.extend(
        b"".join(rand.choices(ops, k=rand.randrange(1, 180))) + b"\xc3"
        for _ in range(80)
    )
    pe, starts = program(bodies)
    code.write_bytes(pe)
    addrs = [f"{a:x}" for a in starts]
    for limit, skip in [(5, 0), (2, 3), (65, 5), (1, 4095), (1, 4096)]:
        cmd = f"function-asm {','.join(addrs)} {limit} {skip}\n"
        result, trace = run(code, cmd)
        golden, _ = run(
            code,
            "".join(f"function-asm {a} {limit} {skip}\n" for a in addrs),
            gpu="off",
        )
        assert [f["answer"] for f in result[0]["functions"]] == golden, (
            limit,
            skip,
            trace,
        )
        if mode == "on":
            key = "functions" if limit <= 64 else "decode"
            assert re.search(rf"{key}=[1-9]", trace), trace
            kernel = "pages" if limit <= 64 else "decode"
            dispatches = re.search(rf"\b{kernel}=(\d+)", trace)
            assert dispatches and int(dispatches[1]) >= 2, trace
    if mode == "on":
        cmd = f"function-asm {starts[0]:x},{starts[1]:x} 3\n"
        answers, first_trace = run(code, cmd, gpu="auto")
        assert answers == run(code, cmd, gpu="off")[0] and "dfa GPU" not in first_trace, first_trace

    # Cached instruction order must work with new page sizes, inferred or
    # partial listings, duplicate ranges, and alternate addresses in one function.
    first_batch = f"function-asm {','.join(addrs)} 5\n"
    selected = ",".join((addrs[9], addrs[6], "unmapped", f"{starts[0]+2:x}", addrs[9], addrs[-1]))
    requests = [first_batch, f"function-asm {selected} 3 4\n",
                f"function-asm {selected} 65 4100\n", f"function-asm {selected} 1\n"]
    session, reused_trace = run(code, "".join(requests))
    assert session == [run(code, request, gpu="off")[0][0] for request in requests]
    if mode == "on":
        _, first_trace = run(code, first_batch)
        counters = r"\b(?:decode|pages|functions|upload)=(\d+)"
        assert re.findall(counters, first_trace) == re.findall(counters, reused_trace), reused_trace
    data = f"guards {starts[0] + 7:x}\nguards {starts[0] + 4:x}\nguards {starts[0] + 8:x}\nguards {starts[11] + 8:x}\n"
    answers, trace = run(code, data)
    assert (
        answers[0]["lines"][0]["rva"] == starts[0] + 2
        and "taken:" in answers[0]["lines"][0]["text"]
    )
    assert "test eax, eax" in answers[0]["lines"][0]["text"]
    assert "fall-through:" in answers[1]["lines"][0]["text"]
    assert "boundary" in answers[2]["scope"] and not answers[3]["lines"]
    if mode == "on":
        assert re.search(r"reverse=[1-9]", trace), trace

    # Cross the host/device pipeline's staging boundary. A mix of ordinary
    # and extended encodings gives each CPU formatting job distinct evidence.
    parts = []
    for i in range(74):
        prefix = bytes.fromhex("f3 0f 1e fa") if i % 3 == 0 else b""
        prefix += b"\xb8" + struct.pack("<I", i) + b"\xc3"
        parts.append(prefix.ljust(61440, b"\x90"))
    pe, entries = program(parts)
    code.write_bytes(pe)
    commands = [f"{ip:x}" for ip in reversed(entries)]
    request = f"function-asm {','.join(commands)} 8\n"
    rows, batch_trace = run(code, request + "search-in 0..2 MZ\n")
    single, _ = run(code, "".join(f"function-asm {ip} 8\n" for ip in commands), gpu="off")
    assert [item["answer"] for item in rows[0]["functions"]] == single
    assert [(hit["offset"], hit["encoding"]) for hit in rows[1]["hits"]] == [(0, "ascii")]
    if mode == "on":
        launches = re.search(r"\bdecode=(\d+)", batch_trace)
        assert launches and int(launches[1]) >= 2, batch_trace
        assert re.search(r"\bsearch=[1-9]", batch_trace), batch_trace

    # Many addresses can resolve to just two functions. Preserve every spelling
    # and its position in the reply while staging the two extents only once.
    roots = [f"{entries[i]:x}" for i in (0, 1)]
    aliases = [f"{entries[i % 2] + i % 16:x}" for i in range(96)]
    def batch_command(addresses):
        return f"function-asm {','.join(addresses)} 8\n"

    unique, unique_trace = run(code, batch_command(roots))
    repeated, repeated_trace = run(code, batch_command(aliases))
    expected = unique[0]["functions"]
    for i, entry in enumerate(repeated[0]["functions"]):
        assert entry == {**expected[i % 2], "address": aliases[i]}, entry
    assert len(repeated[0]["functions"]) == len(aliases)
    if mode == "on":
        assert re.findall(r"\b(?:decode|upload)=(\d+)", repeated_trace) == re.findall(
            r"\b(?:decode|upload)=(\d+)", unique_trace), repeated_trace

    # Every diamond reaches both arms. A forward jump around padding breaks
    # the address run, and the following pages cross a packed-length checkpoint.
    diamond = bytes.fromhex("85 d2 74 05 41 8b 08 eb 03 41 8b 09 41 89 0a")
    prefix = diamond * 333 + b"\xeb\x09" + b"\xcc" * 9
    pe, starts = program([prefix + diamond * 271 + b"\xc3", b"\xc3"])
    code.write_bytes(pe)
    first = starts[0]
    addresses = ([(first + 15 * n + k) for n in range(333) for k in (0, 2, 4, 7, 9, 12)]
                 + [first + 333 * 15]
                 + [(first + len(prefix) + 15 * n + k) for n in range(271) for k in (0, 2, 4, 7, 9, 12)]
                 + [first + len(prefix) + 271 * 15])
    skips = (0, 127, 129, 1996, 1999, 2000, 2303, len(addresses)-2, len(addresses))
    cmd = "".join(f"function-asm {first:x},{starts[1]:x} 5 {skip}\n" for skip in skips)
    pages,_ = run(code,cmd)
    for skip,page in zip(skips,pages):
        body = page["functions"][0]["answer"]
        assert [row["rva"] for row in body["lines"]] == addresses[skip:skip+5]
        assert body["limited"] == (skip+5<len(addresses))

    # Cross the ordinary function view's 4096 instruction cap. All direct taken
    # edges jump to the last return. The first return is reached by fall-through.
    count = 6500
    tail = count * 8 + 1
    wide_cfg = (
        b"".join(
            b"\x85\xc0\x0f\x84" + struct.pack("<i", tail - (i + 1) * 8)
            for i in range(count)
        )
        + b"\xc3\xc3"
    )
    # From the shared return the reverse traversal grows to 6500 blocks,
    # then narrows through the optional additions at the entry.
    prologue = bytes.fromhex("85 c9 74 02 ff c0") * 192
    pe, starts = program([prologue + wide_cfg, bodies[0]])
    code.write_bytes(pe)
    a = starts[0] + len(prologue) + tail
    b = a - 1
    query = f"guards {a:x} 1\nguards {b:x} 2\nguards {b:x} 2 2\nguards {a:x} 1\n"
    answers, trace = run(code, query)
    assert answers == run(code, query, gpu="off")[0]
    assert len(answers[0]["lines"]) == 1 and answers[0] == answers[3]
    assert (
        answers[1]["next_skip"] == 2
        and answers[1]["lines"][-1]["rva"] > answers[2]["lines"][0]["rva"]
    )
    if mode == "on":
        assert re.search(r"guards=[1-9]", trace), trace
        assert 0 < int(re.search(r"\breverse=(\d+)", trace)[1]) < 12, trace

    # Looking up another function's condition must keep the original graph and its results.
    pair = f"guards {a:x} 1\nguards {starts[1]+7:x} 2\n"
    once, once_trace = run(code, pair)
    twice, twice_trace = run(code, pair * 2)
    assert twice == once * 2 and all(page["lines"] for page in once)
    if mode == "on":
        counters = r"\b(?:decode|reverse|guards|upload)=(\d+)"
        assert re.findall(counters, once_trace) == re.findall(counters, twice_trace), twice_trace

    # Alternate direct arrivals and exits. Equal-distance choices are sorted
    # by address even on a backward seek into an already consumed prefix.
    count=1200
    body=b"".join(b"\x85\xc9\x0f\x84"+struct.pack("<i",8*(count-i-1)+(i%2)) for i in range(count))
    pe,(entry,)=program([body+b"\xc3\xc3"])
    code.write_bytes(pe)
    target=entry+len(body)+1
    expected=[entry+8*i+2 for parity in (1,0) for i in range(parity,count,2)]
    pages=[(0,1),(1,12),(595,25),(0,7),(890,120),(700,53),(1199,1),(1200,4)]
    replies,_=run(code,"".join(f"guards {target:x} {width} {skip}\n" for skip,width in pages))
    for answer,(skip,width) in zip(replies,pages,strict=True):
        assert [row["rva"] for row in answer["lines"]]==expected[skip:skip+width],answer
        assert answer["limited"]==(skip+width<count)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        check(Path(sys.argv[1]).resolve(), sys.argv[2], Path(d))
