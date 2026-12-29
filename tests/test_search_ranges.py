"""Exercise batch filters and sparse-file boundaries through the public CLI."""
import ctypes
import hashlib
import json
import struct
import zlib
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile


def sparse(file):
    if os.name != "nt":
        return False
    import msvcrt
    returned = ctypes.c_ulong()
    return bool(ctypes.windll.kernel32.DeviceIoControl(
        ctypes.c_void_p(msvcrt.get_osfhandle(file.fileno())), 0x900c4,  # FSCTL_SET_SPARSE
        None, 0, None, 0, ctypes.byref(returned), None))


def content_stamp(path):
    root = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(512 << 10):
            root.update(hashlib.sha256(chunk).hexdigest().encode("ascii"))
    return f"ARSCHK01content-512k-v1:{path.stat().st_size}:{root.hexdigest()}".encode("ascii")


def check_saved_index(path, created, budget):
    # Windows search indexes require a file version independent of timestamps.
    # Detect the volume capability separately from whether DFA wrote a file.
    saved, = created
    assert saved.stat().st_size < budget
    if os.name == "nt":
        kernel = ctypes.windll.kernel32
        root = ctypes.create_unicode_buffer(32768)
        flags = ctypes.c_ulong()
        assert kernel.GetVolumePathNameW(str(path), root, len(root))
        assert kernel.GetVolumeInformationW(root.value, None, 0, None, None, ctypes.byref(flags), None, 0)
        if not flags.value & 0x02000000:  # FILE_SUPPORTS_USN_JOURNAL
            # A timestamp may locate a cache file. Only an independently
            # verified digest of every byte admits a negative block mask.
            assert saved.read_bytes().startswith(content_stamp(path)), saved
    return saved


def query(binary, path, words, *flags):
    proc = subprocess.run([binary, path, *("--search=" + w for w in words), *flags, "--json"],
                          check=True, capture_output=True, timeout=60)
    return [json.loads(line) for line in proc.stdout.splitlines()]


def session_hits(binary, path, words, *flags):
    commands = "".join(f"search {word}\n" for word in words)
    output = subprocess.check_output([binary, path, "--session", *flags], input=commands.encode(), timeout=20)
    return [json.loads(line)["hits"] for line in output.splitlines()]


def check_image_locations(binary, tmp):
    from test_native_query import image as pe
    from test_native_elf import image as elf
    from test_native_macho import image as macho

    path = tmp / "orders.bin"

    def one(*flags):
        return json.loads(subprocess.check_output([binary, path, "--json", *flags], timeout=15))

    def file_only(row):
        assert row["at"] == f'off:0x{row["offset"]:x}', row
        assert not {"rva", "va", "section", "segment"}.intersection(row), row

    data = pe()
    data[0x430:0x43a] = "hello".encode("utf-16le")
    data[0x4fe:0x503] = b"hello"  # valid start but reaches raw padding
    data.extend(bytes(8 << 20))
    data[-5:] = b"hello"  # overlay
    path.write_bytes(data)
    hits = query(binary, path, ["hello"], "--search-index", "--gpu=off")
    assert query(binary, path, ["hello"]) == hits
    # An explicitly restricted search also clips its context at the section start.
    selected = query(binary, path, ["hello"], "--search-in=.rdata")
    assert selected == [dict(hits[0], context=hits[0]["context"][48:]), hits[1]], selected
    assert [h["offset"] for h in hits] == [0x400, 0x430, 0x4fe, len(data)-5], hits
    assert [h["at"] for h in hits[:2]] == ["str:0x400", "wstr:0x430"], hits
    for h in hits[:2]:
        assert (h["section"], h["rva"]) == (".rdata", 0x2000+h["offset"]-0x400), h
        assert h["va"] == hex(0x140000000+h["rva"]), h
    for h in hits[2:]:
        file_only(h)
    assert one("--bytes="+hits[1]["at"], "--native-limit=4")["bytes"] == "68 00 65 00"
    inside = one("--search=ell", "--search-limit=1")
    assert inside["at"] == "str:0x401" and inside["rva"] == 0x2001
    assert one("--xref="+inside["at"])["lines"][0]["rva"] == 0x1005

    # A short overlapping alias in either coordinate system must not
    # contaminate unambiguous hits on either side, even in the same scan.
    for virtual in (False, True):
        data = pe()
        data[0x410:0x415] = data[0x430:0x435] = b"hello"
        struct.pack_into("<H", data, 0x86, 3)
        alias = 0x98 + 240 + 2*40
        struct.pack_into("<8sIIII", data, alias, b".alias", 3, 0x2012 if virtual else 0x2100,
                         3, 0x500 if virtual else 0x412)
        path.write_bytes(data)
        first, middle, last = query(binary, path, ["hello"])
        assert first["rva"] == 0x2000 and last["rva"] == 0x2030, (first, last)
        file_only(middle)

    # A high preferred VA must remain lossless in JavaScript. ELF
    # section names describe a smaller range than the PT_LOAD segment.
    data = elf(0xfeedface80000000)
    data[0x310:0x314] = b"VAT\0"
    path.write_bytes(data)
    usd, vat = query(binary, path, ["USD", "VAT"])
    assert usd["section"] == ".rodata" and usd["va"] == "0xfeedface80002000", usd
    assert vat["segment"] == "LOAD2" and "section" not in vat and vat["rva"] == 0x2010, vat
    assert one("--xref="+usd["at"])["lines"][0]["rva"] == 0x1005
    path.write_bytes(macho())
    row = one("--search=USD")
    assert row["section"] == "__cstring" and row["rva"] == 0x400 and row["va"] == "0x100000400", row
    path.write_bytes(b"hello raw")
    row = one("--search=hello")
    assert set(row) == {"file", "offset", "encoding", "needle", "context"}, row


def check_sparse_rewrite(binary, path):
    if os.name != "nt":
        return
    import msvcrt
    size = 24 << 20
    for i in range(4):
        word = f"rewritten-record-{i}"
        at = (21 << 20) + i * 113
        with path.open("wb", buffering=0) as out:
            if not sparse(out):
                return
            out.truncate(size)
            bounds = (ctypes.c_int64 * 2)(0, size)
            returned = ctypes.c_ulong()
            if not ctypes.windll.kernel32.DeviceIoControl(
                    ctypes.c_void_p(msvcrt.get_osfhandle(out.fileno())), 0x980c8,  # FSCTL_SET_ZERO_DATA
                    ctypes.byref(bounds), ctypes.sizeof(bounds), None, 0, ctypes.byref(returned), None):
                return
            for pos in range(65536, 18 << 20, 3 << 16):
                out.seek(pos)
                out.write(b"row")
            out.seek(at)
            out.write(word.encode())
        # No fsync or pre-read. Query immediately after closing the writer.
        if i == 3:
            assert session_hits(binary, path, [word], "--gpu=off") == [[{"offset": at, "encoding": "ascii"}]]
        else:
            hits = query(binary, path, [word, "absent-row"] if i == 2 else [word], "--gpu=off")
            assert [hit["offset"] for hit in hits] == [at]


def check_many_prefixes(binary, path):
    # Lots of different UTF-8 and UTF-16 prefixes, including a byte which
    # resembles an ASCII letter inside a non-ASCII UTF-16 code unit.
    batch = ["\u0141Bill", "Ledger", *(chr(0x4e00+i)+"\u53f7" for i in range(48))]
    for short in ("", "!", "~!", "Q~!"):
        words = batch+([short] if short else [])
        data = bytearray(b"\x13" * 65539)
        marks = [(31, 0, "utf16le"), (64, 1, "ascii"), (127, 2, "utf8"),
                 (1023, 49, "utf16le"), (4095, 48, "utf8")]
        if short:
            marks += [(8191, 50, "ascii"), (16384, 50, "utf16le"), (len(data)-len(short), 50, "ascii")]
        for at, index, encoding in marks:
            word = words[index].lower() if index == 1 else words[index]
            raw = word.encode("utf-16le" if encoding == "utf16le" else "utf-8")
            data[at:at+len(raw)] = raw
        if len(short) == 1:
            marks.insert(-2, (16384, 50, "ascii"))
        data[511:521] = "\u0161Bill".encode("utf-16le")
        path.write_bytes(bytes(13)+data+bytes(2))
        rows = query(binary, path, words, "--gpu=off", "--search-ignore-case",
                     f"--search-in=d..{13+len(data):x}")
        got = [(h["offset"]-13, words.index(h["needle"]), h["encoding"]) for h in rows]
        assert got == marks, got


def check_continuous_search(binary, path):
    # Cross the CPU prefix, worker boundaries, sequential read windows and
    # the last partial window. The same match can satisfy several patterns.
    mib = 1 << 20
    words = ["Receipt", "Receipt-AB", "ABAB", "領収書", "Stock-count", "Deposit", "Catalog", "Invoice"]
    small = words[:3]
    field = "daily-balance"
    starts = [mib-3+d-1 for d in (128 << 10, mib, 3*mib, 7*mib)]
    with path.open("wb") as out:
        block = b"." * mib
        for _ in range(129):
            out.write(block)
        out.write(b"Receipt-AB")
        for boundary, text, encoding in [
                (mib, "Receipt-AB", "ascii"),
                (mib + (1 << 18), "ABABABABAB", "ascii"),
                (3 * mib, "Receipt-AB", "utf-16le"),
                (5 * mib, "領収書", "utf-8"),
                (127 * mib, "領収書", "utf-16le")]:
            out.seek(boundary - 3)
            out.write(text.encode(encoding))
        for index, at in enumerate(starts):
            codec = "utf-16le" if index%2 else "ascii"
            out.seek(at-len("week ".encode(codec)))
            out.write(("week "+field+" written").encode(codec))
    hits = query(binary, path, words, "--gpu=off")
    expected = [(mib-3, 0), (mib-3, 1), (mib+(1<<18)-3, 2), (mib+(1<<18)+1, 2),
                (3*mib-3, 0), (3*mib-3, 1), (5*mib-3, 3), (127*mib-3, 3),
                (129*mib, 0), (129*mib, 1)]
    assert [(h["offset"], words.index(h["needle"])) for h in hits] == expected, hits
    assert query(binary, path, small, "--gpu=auto") == [h for h in hits if h["needle"] in small]
    assert query(binary, path, words, "--gpu=off", "--search-limit=1") == hits[:1]
    selected = f"--search-in={mib-3:x}..{129*mib+7:x}"
    chosen = query(binary, path, ["Receipt"], "--gpu=off", selected)
    assert [h["offset"] for h in chosen] == [mib-3, 3*mib-3, 129*mib], chosen
    assert chosen[0]["context"].startswith("Receipt-AB") and chosen[-1]["context"].endswith("Receipt")
    assert query(binary, path, ["Receipt"], selected, "--search-limit=1") == chosen[:1]
    # The selected stream starts at an odd offset. Carry the same suffix
    # across the initial capped probe and subsequent reads, with no replay.
    batch = [field, *words[4:]]
    fields = query(binary, path, batch, selected, "--gpu=off", "--search-limit=4")
    assert [h["offset"] for h in fields] == starts, fields
    assert [h["encoding"] for h in fields] == ["ascii", "utf16le"]*2
    assert all("week "+field+" written" in h["context"] for h in fields), fields
    assert query(binary, path, [field], selected, "--gpu=off") == fields
    assert query(binary, path, words, "--search-index", "--gpu=off") == hits
    assert query(binary, path, words, "--gpu=off") == hits
    # A complete negative sweep may prepare the very next search. Keep
    # both clipped edges and the unaligned wide starts eligible.
    region = selected.split("=", 1)[1]
    commands = [f"search-in {region} ledger-night", f"search-in {region} {field.upper()}",
                *(["search-next"]*4), f"search-in {region} receipt", *(["search-next"]*3)]
    output = subprocess.check_output([binary, path, "--gpu=off", "--session-compact",
                                      "--search-ignore-case", "--native-limit=1"],
                                     input=("\n".join(commands)+"\n").encode(), timeout=30)
    replies = list(map(json.loads, output.splitlines()))
    assert len(replies) == len(commands) and not replies[0]["hits"], replies
    assert [h["offset"] for row in replies[1:6] for h in row["hits"]] == starts, replies
    assert [h["offset"] for row in replies[6:] for h in row["hits"]] == [h["offset"] for h in chosen], replies
    check_gapped_capture(binary, path)


def check_gapped_capture(binary, path):
    # Reuse the large file above as Memory64List backing data. Records are
    # contiguous on disk, disjoint in memory and offset from read boundaries.
    from test_native_query import image
    from test_runtime_image import BASE, dump
    count, size = 256, (512 << 10) + 31
    stride = size + 4096
    extent = 0x2000 + count*stride
    header = image()[:0x200]
    struct.pack_into("<I", header, 0x98+56, extent)
    struct.pack_into("<IIII", header, 0x98+240+40+8, extent-0x2000, 0x2000, 0, 0)
    records = [(BASE+0x2000+i*stride, b"") for i in range(count)]
    prefix = dump([(BASE, "Receipts.exe")], [(BASE, header), *records])
    struct.pack_into("<I", prefix, 32+24+4+8, extent)
    table, = struct.unpack_from("<I", prefix, 52)
    for i in range(count):
        struct.pack_into("<Q", prefix, table+16+16*(i+1)+8, size)
    lo, field = len(prefix), "week-total"
    starts = [(128 << 10)-2, (1 << 20)-3, (3 << 20)-3, count*size-len(field)]
    with path.open("r+b") as out:
        out.write(prefix)
        for index, at in enumerate(starts):
            out.seek(lo+at)
            out.write(field.encode("utf-16le" if index == 2 else "ascii"))
        # The first physical "xyxyxy" crosses an RVA gap. Its overlapping
        # successor is entirely in the next record and must survive.
        out.seek(lo+size-2)
        out.write(b"xyxyxyxy")
        out.seek(lo+2*size-3)
        out.write(b"joined")
    batch = [field, "xyxyxy", "joined", "billed", "sold", "credit", "debit", "card"]
    selected = "--search-in=.rdata"
    rows = query(binary, path, batch, selected, "--gpu=off")
    assert [h["offset"]-lo for h in rows] == [starts[0], size, *starts[1:]], rows
    assert rows[1]["context"].startswith("xyxyxy") and rows[-1]["context"].endswith(field)
    assert rows[3]["encoding"] == "utf16le"
    assert query(binary, path, batch, selected, "--search-limit=2") == rows[:2]
    assert query(binary, path, ["xyxyxy"], selected, "--gpu=off") == rows[1:2]
    # Session workers can reject whole chunks, but a hit must be verified
    # against the original run. A later hit may need several continuations.
    commands = ["search-in .rdata joined", f"search-in .rdata {field}", *(["search-next"]*4),
                "search-in .rdata joined"]
    output = subprocess.check_output([binary, path, "--gpu=off", "--session-compact", "--native-limit=1"],
                                     input=("\n".join(commands)+"\n").encode(), timeout=30)
    replies = list(map(json.loads, output.splitlines()))
    assert len(replies) == len(commands) and not replies[0]["hits"] and not replies[-1]["hits"], replies
    assert [h["offset"]-lo for row in replies for h in row["hits"]] == starts, replies


def check_periodic_index(binary, tmp, cache):
    path = tmp / "catalog.dat"
    record = b"".join(
        b"landscape/" + region + b"/stone_" + digits + b".dds, version=1 readonly\n"
        for region in (b"desert", b"forest", b"valley", b"coast")
        for digits in (b"0123456789", b"9876543210", b"8642097531")
    )
    size = (8 << 20) + 515
    block = 256 << 10
    data = bytearray((record * (size // len(record) + 1))[:size])
    boundary = 5 * block
    original_prefix = data[boundary-3:boundary].decode("ascii")
    words = ["stone_999999.dds", original_prefix + "目录尾部"]
    # The first edit leaves the header, midpoint and tail probes intact. The
    # second starts in a periodic block and ends in its neighbor.
    hits = [(block + 19203, words[0].encode("utf-16le")), (boundary - 3, words[1].encode())]
    for pos, value in hits:
        data[pos:pos+len(value)] = value
    path.write_bytes(data)
    expected = query(binary, path, words)
    assert [(r["offset"], r["encoding"]) for r in expected] == [(hits[0][0], "utf16le"), (hits[1][0], "utf8")]
    initial = set(cache.rglob("*.qix"))
    assert query(binary, path, words, "--search-index") == expected
    check_saved_index(path, set(cache.rglob("*.qix")) - initial, 512)
    assert query(binary, path, words) == expected


def check_localized_quick_queries(binary, tmp):
    from header_fixtures import minimal_elf, minimal_pe

    zh = "--report-lang=zh"
    path = tmp / "文件.bin"
    def output(*args):
        return subprocess.check_output([binary, path, *args], timeout=20).decode("utf-8").splitlines()

    macho = struct.pack("<IiiIIIII", 0xfeedfacf, 0x01000007, 3, 2, 1, 24, 0, 0)
    macho += struct.pack("<IIQQ", 0x80000028, 24, 56, 0) + b"\0"
    for payload, english, chinese in (
            (b"data", "unknown  4 bytes", "未知格式  4 字节"),
            (b"\0asm", "WebAssembly  4 bytes (candidate)", "WebAssembly  4 字节（候选）"),
            (minimal_pe(), "PE  1024 bytes  x86  entry_rva 0x1000", "PE  1024 字节  x86  入口相对虚拟地址 0x1000"),
            (minimal_elf(), "ELF  512 bytes  x86-64  entry_va 0x400080", "ELF  512 字节  x86-64  入口虚拟地址 0x400080"),
            (macho, "Mach-O  57 bytes  x86_64  entry_file_offset 0x38", "Mach-O  57 字节  x86_64  入口文件偏移 0x38")):
        path.write_bytes(payload)
        assert output("--header") == [english]
        assert output("--header", zh) == [chinese]
        assert output("--header", "--json") == output("--header", "--json", zh)

    path.write_bytes("ticket 已完成".encode("utf-8"))
    args = ["--search=ticket", "--search=other"]
    assert output(*args, zh) == [
        f'[命中] {path}  偏移=0x0  ascii  搜索词="ticket"  ticket 已完成',
        "搜索完成：文件数=1 字节数=16 命中数=1",
    ]
    assert output(*args, "--search-limit=1", zh)[-1] == "已达到搜索上限：文件数=1 输入文件字节数=16 命中数=1"
    assert output(*args)[0] == f'[HIT] {path}  off=0x0  ascii  needle="ticket"  ticket 已完成'
    assert output(*args, "--json", zh) == output(*args, "--json")


def check_session_filter(binary,tmp,cache):
    path=tmp/"session-blocks.dat"
    step=256<<10
    data=bytearray(b"a"* (48*step+93))
    needles=[("early",30,"ascii"),("coral-5891",19*step+8241,"ascii"),
             ("边界台账",39*step-3,"utf16le"),("omitted-tail",len(data)-15,"ascii")]
    for word,at,encoding in needles:
        raw=word.encode("utf-16le" if encoding=="utf16le" else "ascii")
        data[at:at+len(raw)]=raw
    # Changing fields frustrate a period proof and introduce previously unseen
    # bytes at different vector lanes beyond the first four KiB of each block.
    rng=random.Random(4815)
    for i in range(48):
        at=i*step+5217+i%32
        data[at:at+32]=rng.randbytes(32)
    path.write_bytes(data)
    before=set(cache.rglob("*.qix"))
    def run(commands):
        output=subprocess.check_output([binary,path,"--session","--gpu=off","--search-index","--native-limit=1"],
                                       input=commands.encode(),timeout=20)
        return [json.loads(s) for s in output.splitlines()]
    early,inside=run("search early\nsearch-in 81..880083 missing-order-number\n")
    assert early["hits"]==[{"offset":30,"encoding":"ascii"}] and not inside["hits"]
    assert set(cache.rglob("*.qix"))==before
    # A new word may skip a proven middle range, but must still verify the
    # prefix, the incomplete edge blocks and the unseen end of the file.
    pages=run("search-in 81..880083 missing-order-number\nsearch omitted-tail\nsearch 海外单据\n")
    assert pages[1]["hits"]==[{"offset":len(data)-15,"encoding":"ascii"}] and not pages[2]["hits"]
    check_saved_index(path, set(cache.rglob("*.qix")) - before, 8192)
    for word,at,encoding in needles:
        assert session_hits(binary,path,[word],"--gpu=off")==[[{"offset":at,"encoding":encoding}]]


def check_hot_literals(binary, tmp):
    # Saturate the byte masks. Alternating false candidates collide with
    # the literal at every position under the extra punctuation folding.
    step = 256 << 10
    data = bytearray(random.Random(937).randbytes(96*step+171))
    marker = "Report@Line_0123456789-abcdefghijklmnopqrstuvwxyz"
    alias = marker.replace("@", chr(96))
    for i in range(0, 96, 2):
        at = i*step+137
        data[at:at+len(alias)] = alias.encode()
    points = [(17*step-1, "utf16le"), (17*step+911, "ascii"),
              (63*step-8, "ascii"), (64*step-2, "utf16le"),
              (len(data)-len(marker)*2, "utf16le")]
    for at, encoding in points:
        raw = marker.swapcase().encode("utf-16le" if encoding=="utf16le" else "ascii")
        data[at:at+len(raw)] = raw
    # The low/high bytes of non-ASCII code units can look like letters.
    # They stay exact even in a folded session. Exercise both lookahead
    # boundaries and the transition between different learned filters.
    mixed = "Re\u0141\u4161\U0001f331费率-"+("新"*32)
    mixed_points = [(21*step-1, "utf8"), (32*step-1, "utf16le"), (72*step-63, "utf16le")]
    for at, encoding in mixed_points:
        raw = ("rE"+mixed[2:]).encode("utf-16le" if encoding=="utf16le" else "utf8")
        data[at:at+len(raw)] = raw
    # Three-letter labels may also occur by chance in random data. Use
    # ordinary byte searches for the complete expected page sequence.
    data[35*step-1:35*step+2] = b"SkU"
    data[49*step-3:49*step+3] = "sKU".encode("utf-16le")
    folded = data.lower()
    labels = []
    for raw, encoding in ((b"sku", "ascii"), ("sku".encode("utf-16le"), "utf16le")):
        at = 0
        while (at := folded.find(raw, at)) != -1:
            labels.append((at, encoding))
            at += len(raw)
    del folded
    labels.sort()
    path = tmp/"literals.bin"
    path.write_bytes(data)
    # Build on repeated visits, change both endpoints and drain all pages
    # after a late hit. Exact matching must also reject the aliases.
    for gpu in ("off", "auto"):
        with subprocess.Popen([binary, path, "--session-compact", "--native-limit=1", "--search-ignore-case",
                               "--gpu="+gpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            def query_pages(command):
                hits=[]
                for _ in range(110):
                    proc.stdin.write((command+"\n").encode())
                    proc.stdin.flush()
                    page=json.loads(proc.stdout.readline())
                    hits.extend((hit["offset"],hit["encoding"]) for hit in page["hits"])
                    if not page.get("limited"):
                        return hits
                    command="search-next"
                raise AssertionError(hits)
            for i in range(5):
                assert not query_pages(f"search unavailable-record-{i}")
            lo, hi = points[0][0]+1, points[-1][0]+10
            assert query_pages(f"search-in {lo:x}..{hi:x} {marker}")==points[1:-1]
            for i in range(8):
                assert not query_pages(f"search 未知单据-{i}")
            assert query_pages("search "+mixed)==mixed_points
            assert not query_pages("search "+mixed.replace("\u0141","\u0161"))
            assert not query_pages("search "+mixed.replace("\u4161","\u6161"))
            assert query_pages(f"search-in {21*step:x}..{72*step:x} {mixed}")==mixed_points[1:2]
            for code in ("QTY", "VAT", "PDB"):
                query_pages("search "+code)
            assert query_pages("search SKU")==labels
            assert query_pages(f"search-in {35*step:x}..{49*step:x} sKu")==[
                (pos, enc) for pos, enc in labels if 35*step <= pos and pos+(3 if enc=="ascii" else 6) <= 49*step]
            assert query_pages("search "+marker)==points
            assert not query_pages("search "+marker[:-1]+"!")
            assert len(query_pages("search "+alias))==48
            proc.stdin.close()
            assert proc.wait(timeout=20)==0


def check_boundary_search(binary, tmp):
    path = tmp / "资源.bin"
    words = ["配置", "end-tag"]
    payload = bytearray(8 * 1024 * 1024 + 256)
    offset = (1 << 20) - 1
    payload[offset:offset+4] = words[0].encode("utf-16le")
    payload[-7:] = b"end-tag"
    path.write_bytes(payload)
    for extra in ([], ["--search-index"], []):
        rows = query(binary, path, words, *extra)
        assert [(r["offset"], r["encoding"]) for r in rows] == [(offset,"utf16le"),(len(payload)-7,"ascii")]
        assert all(Path(r["file"]) == path for r in rows)
    assert query(binary, path, words, "--search-limit=1") == rows[:1]
    assert session_hits(binary, path, words) == [
        [{"offset": offset, "encoding": "utf16le"}], [{"offset": len(payload) - 7, "encoding": "ascii"}],
    ]
    empty = tmp / "empty.bin"
    empty.write_bytes(b"")
    other = tmp / "other.bin"
    other.write_bytes(b"other-tag")
    for source in (path, empty):
        proc = subprocess.run([binary, source, "--search=other-tag", "--json"], capture_output=True)
        assert proc.returncode == 1 and not proc.stdout and not proc.stderr, proc
    assert query(binary, other, ["other-tag"])[0]["offset"] == 0
    for flag in ("--search-in=.text", "--search-in=2..1"):
        proc = subprocess.run([binary, path, flag, "--search=end-tag", "--json", "--json-errors"],
                              capture_output=True)
        assert proc.returncode == 3 and not proc.stdout and json.loads(proc.stderr)["error"]["stage"] == "search"


def check_partial_directory(binary, tmp):
    if os.name != "nt":
        return
    from ctypes import wintypes
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateFileW.argtypes = (wintypes.LPCWSTR,wintypes.DWORD,wintypes.DWORD,wintypes.LPVOID,
                                   wintypes.DWORD,wintypes.DWORD,wintypes.HANDLE)
    kernel.CreateFileW.restype = wintypes.HANDLE
    kernel.CloseHandle.argtypes = (wintypes.HANDLE,)
    directory = tmp / "busy-project"
    directory.mkdir()
    locked = directory / "busy.txt"
    locked.write_bytes(b"HiddenTag")
    (directory / "readme.txt").write_bytes(b"VisibleTag")
    handle = kernel.CreateFileW(str(locked),0x80000000,0,None,3,0,None)
    assert handle not in (None,wintypes.HANDLE(-1).value)
    try:
        for word, expected in (("HiddenTag",1),("VisibleTag",0)):
            proc = subprocess.run([binary,directory,"--search="+word,"--json","--json-errors"],capture_output=True)
            assert proc.returncode == expected and bool(proc.stdout) == (expected == 0)
            assert json.loads(proc.stderr) == {"warning":"partial_search","unreadable":1,"first_path":str(locked)}
            localized = subprocess.run([binary, directory, "--search="+word, "--report-lang=zh"], capture_output=True,
                                       encoding="utf-8", timeout=20)
            assert localized.returncode == expected
            assert localized.stderr.splitlines() == [f"搜索未完成：无法读取的路径数=1  首个路径={locked}"]
            assert localized.stdout.splitlines()[-1] == f"搜索部分完成：文件数=1 字节数=10 命中数={1-expected}"
            machine = subprocess.run([binary, directory, "--search="+word, "--json", "--json-errors", "--report-lang=zh"],
                                     capture_output=True, timeout=20)
            assert (machine.returncode, machine.stdout, machine.stderr) == (proc.returncode, proc.stdout, proc.stderr)
    finally:
        kernel.CloseHandle(handle)


def main():
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        dense, holes = [Path(tmp) / name for name in ("dense.bin", "sparse.bin")]
        cache = Path(tmp) / "filters"
        os.environ["DFA_CACHE"] = str(cache)
        check_many_prefixes(binary, Path(tmp) / "prefixes.bin")
        check_sparse_rewrite(binary, Path(tmp) / "rewrite.bin")
        words = ["ĀB", "测Anchor", *(f"Control{i:02d}Test" for i in range(12))]
        length = 16 * (1 << 20) + 93
        writes = [(65536, b"\x01B\0"), (2**20 - 3, b"control02test"),
                  (5*2**20-7, "测aNCHOR".encode("utf-16le")),
                  (6*2**20+8, "Control09Test".encode("utf-16le")),
                  (length-13, b"Control11Test")]
        expected = [(65535, "utf16le"), (2**20-3, "ascii"), (5*2**20-7, "utf16le"),
                    (6*2**20+8, "utf16le"), (length-13, "ascii")]
        for path in (dense, holes):
            with path.open("wb") as out:
                if path == holes:
                    sparse(out)
                else:
                    for _ in range(16):
                        out.write(bytes(1 << 20))
                out.truncate(length)
                for offset, data in writes:
                    out.seek(offset)
                    out.write(data)
        for limit in (0, 1, 3):
            flags = ["--search-ignore-case"]
            if limit:
                flags.append(f"--search-limit={limit}")
            outputs = []
            for path in (dense, holes):
                rows = query(binary, path, words, *flags)
                assert [(r["offset"], r["encoding"]) for r in rows] == expected[:limit or None], rows
                for r in rows:
                    del r["file"]
                outputs.append(rows)
            assert outputs[0] == outputs[1]  # includes context from either side of a hole
        expected_rows = query(binary,dense,words,"--search-ignore-case")
        assert query(binary,dense,words,"--search-ignore-case","--search-index") == expected_rows
        saved = check_saved_index(dense, set(cache.rglob("*.qix")), 8192)
        assert query(binary,dense,words,"--search-ignore-case") == expected_rows
        # A sparse scan may skip holes. A subsequent word must still find the other allocated extent.
        assert query(binary, holes, ["Control11Test"], "--search-index")[0]["offset"] == length - 13
        assert query(binary, holes, ["测Anchor"], "--search-ignore-case")[0]["offset"] == 5 * 2**20 - 7
        # A selected standalone range must retain the leading zero of a wide
        # match in a hole but cannot borrow the byte before the selection.
        for lo, first in ((65535, 0), (65536, 1)):
            flags = ["--search-ignore-case", f"--search-in={lo:x}..{length-1:x}"]
            replies = []
            for path in (dense, holes):
                rows = query(binary, path, words, *flags)
                assert [(r["offset"], r["encoding"]) for r in rows] == expected[first:-1], rows
                for row in rows:
                    del row["file"]
                replies.append(rows)
            assert replies[0] == replies[1]
        # Expand and shrink the selected area, cutting through data and holes.
        # Include an unaligned UTF-16LE hit starting in the preceding hole.
        commands = (f"search-in 0x800005..0x{length:x} Control11Test\n"
                    "search-in 0xffff..0x900005 ĀB\n"
                    "search-in 0x10000..0x900005 ĀB\n"
                    "search-in 0xffffd..0x100001 control02test\n"
                    "search control02test\n"
                    "search-in 0x4ffff9..0x900005 测aNCHOR\n")
        replies = subprocess.check_output([binary,holes,"--session-compact","--gpu=off"],
                                          input=commands.encode(),timeout=20)
        assert [[h["offset"] for h in json.loads(line)["hits"]] for line in replies.splitlines()] == [
            [length-13], [65535], [], [], [(1<<20)-3], [(5<<20)-7]],replies
        # Sparse workers may find later hits before the one at the end of
        # the first batch. Keep order and both encodings at the same offset.
        fragment = Path(tmp) / "fragments.bin"
        positions = [129, 257, 258, 511, 535]
        with fragment.open("wb") as out:
            sparse(out)
            for i in range(536):
                out.seek(i*(128<<10)+93)
                out.write(b"q\0" if i in positions else b"x\0")
        offsets = [i*(128<<10)+93 for i in positions for _ in range(2)]
        for limit in (1,3,10):
            found=query(binary,fragment,["q"],"--gpu=off",f"--search-limit={limit}")
            assert [r["offset"] for r in found]==offsets[:limit],found
        commands = "search q\n"+"search-next\n"*3
        replies = subprocess.check_output([binary,fragment,"--session-compact","--gpu=off"],
                                          input=commands.encode(),timeout=20)
        assert [r["offset"] for line in replies.splitlines() for r in json.loads(line)["hits"]]==offsets,replies
        terms=["q","missing_item","other"]+[f"unused{i}" for i in range(9)]
        with fragment.open("r+b") as out:
            out.seek((128<<10)*321)
            out.write(b"other")
            out.seek((128<<10)*399)
            out.write(b"\x01B\0")
        terms.append("ĀB")
        expected=sorted(offsets+[(128<<10)*321,(128<<10)*399-1])
        matches=query(binary,fragment,terms,"--gpu=off")
        assert [r["offset"] for r in matches]==expected,matches
        assert query(binary,fragment,terms,"--gpu=auto")==matches
        assert query(binary,fragment,terms,"--search-limit=7","--gpu=auto")==matches[:7]
        # An existing v1 mask admits all candidates; asking to build again
        # must consume it directly and leave the file intact.
        blocks=(dense.stat().st_size+(256<<10)-1)//(256<<10)
        payload=b"\xff"*(64*blocks)
        legacy=b"ARSBLK01"+struct.pack("<I",zlib.crc32(payload))+payload
        if saved.read_bytes().startswith(b"ARSCHK01"):
            prefix=content_stamp(dense)
            # A structurally valid negative mask with the wrong content
            # fingerprint must not hide any existing matches.
            bad=prefix[:-1]+(b"0" if prefix[-1:]!=b"0" else b"1")
            negative=bytes(len(payload))
            saved.write_bytes(bad+b"ARSBLK01"+struct.pack("<I",zlib.crc32(negative))+negative)
            assert query(binary,dense,words,"--search-ignore-case")==expected_rows
            legacy=prefix+legacy
        saved.write_bytes(legacy)
        assert query(binary,dense,words,"--search-index","--search-ignore-case")==expected_rows
        assert session_hits(binary, dense, ["Control02Test"], "--search-ignore-case") == [
            [{"offset": (1 << 20) - 3, "encoding": "ascii"}]
        ]
        assert saved.read_bytes()==legacy
        # Include matches spanning a block, an odd UTF-16 start, and a
        # pattern whose verified suffix is longer than the indexed prefix.
        needle = "abcd"*31
        with dense.open("r+b") as out:
            out.seek(3*(256<<10)-1)
            out.write(needle.encode("utf-16le"))
        raw = query(binary,dense,[needle])
        assert raw[0]["offset"] == 3*(256<<10)-1
        assert query(binary,dense,[needle],"--search-index")==raw
        assert query(binary,dense,[needle])==raw
        for f in cache.rglob("*.qix"):
            content=bytearray(f.read_bytes()); content[-1]^=255; f.write_bytes(content)
        assert query(binary,dense,[needle])==raw
        assert session_hits(binary, dense, [needle]) == [[{"offset": 3 * (256 << 10) - 1, "encoding": "utf16le"}]]
        # Changing matcher (or adding words that never occur) must preserve
        # the first match, including an earlier UTF-16LE hit at an odd offset.
        lookup=Path(tmp)/"ordered.bin"
        lookup.write_bytes(b"x"+ "配置文件".encode("utf-16le") + bytes(80) + "晚点".encode())
        for names in (["晚点","配置文件"],["晚点","配置文件",*(f"absent{i}" for i in range(7))]):
            rows=query(binary,lookup,names,"--search-limit=1")
            assert len(rows)==1 and rows[0]["offset"]==1 and "配置文件" in rows[0]["context"]
        assert "晚点" in query(binary,lookup,["晚点"])[0]["context"]
        lookup.write_bytes(b"banana")
        text=subprocess.check_output([binary,lookup,"--search=ban","--search=banana"]).decode("utf8")
        assert 'needle="ban"' in text and 'needle="banana"' in text
        for args in (["--json", "--header", lookup], ["--json", lookup, "--header"], [lookup, "--json", "--header"]):
            header = subprocess.run([binary, *args], capture_output=True)
            assert header.returncode == 0 and json.loads(header.stdout)["bytes"] == lookup.stat().st_size, header
        for name in ("--version", "--json-errors", "--"):
            (lookup.parent / name).write_bytes(b"literal-path")
            literal = subprocess.run([binary, "--json", "--search=literal-path", "--", name],
                                     cwd=lookup.parent, capture_output=True)
            assert literal.returncode == 0 and json.loads(literal.stdout)["offset"] == 0, literal
        for action in ("--header", "--explain=entry"):
            mixed = subprocess.run([binary, lookup, "--search=txt", action, "--json-errors"], capture_output=True)
            assert mixed.returncode == 2 and not mixed.stdout
            assert "--search cannot be combined" in json.loads(mixed.stderr)["error"]["message"]
        missing=subprocess.run([binary,lookup,"--search-ignore-case","--json-errors"],capture_output=True)
        assert missing.returncode==2 and not missing.stdout and "--search" in json.loads(missing.stderr)["error"]["message"]
        assert [r["offset"] for r in query(binary,lookup,["ana"])]==[1]
        lookup.write_text("订单编号 Ticket123 已完成",encoding="utf-8")
        row,=query(binary,lookup,["Ticket123"])
        assert row["context"]=="............ Ticket123 ........."
        assert row["text_context"]=="订单编号 Ticket123 已完成" and row["offset"]==13
        # A directory search can contain its configured cache. Explicit file
        # queries may still inspect those bytes, including the format magic.
        index_file=next(cache.rglob("*.qix"))
        magic=index_file.read_bytes()[:8].decode("ascii")
        assert query(binary,index_file,[magic])[0]["offset"]==0
        gone=subprocess.run([binary,Path(tmp),"--search="+magic,"--json"],capture_output=True)
        assert gone.returncode==1 and not gone.stdout, (gone.returncode, gone.stdout[:512], gone.stderr[:512])
        # Only the configured directory is private. Preserve ordinary input
        # directories with the same name, including from a relative root.
        unrelated = Path(tmp)/"project"/"dfa-xrefs-v1"/"sample.txt"
        unrelated.parent.mkdir(parents=True)
        unrelated.write_text(magic, encoding="ascii")
        listed = subprocess.check_output([binary, ".", "--search="+magic, "--json"], cwd=tmp)
        assert Path(json.loads(listed)["file"]).name == unrelated.name, listed
        current=Path(tmp)/"current.txt"
        replacement=Path(tmp)/"updated.txt"
        for path,marker in ((current,b"OldLabel"),(replacement,b"NewLabel")):
            path.write_bytes(marker+b"."*((8<<20)-len(marker)))
            os.utime(path, (1700000000,1700000000))
        assert query(binary,current,["OldLabel"],"--search-index")[0]["offset"]==0
        shutil.copy2(replacement,current)
        for flags in ([],["--search-index"],[]):
            assert query(binary,current,["NewLabel"],*flags)[0]["offset"]==0
        old = subprocess.run([binary, current, "--search=OldLabel", "--json"], capture_output=True)
        assert old.returncode == 1 and not old.stdout and not old.stderr
        if os.name=="nt":
            # CopyFile2 also copies ChangeTime. Install two saved versions with
            # identical basic timestamps against one destination file identity.
            kernel=ctypes.WinDLL("kernel32",use_last_error=True)
            from ctypes import wintypes
            kernel.CreateFileW.argtypes=[wintypes.LPCWSTR,wintypes.DWORD,wintypes.DWORD,wintypes.LPVOID,wintypes.DWORD,wintypes.DWORD,wintypes.HANDLE]
            kernel.CreateFileW.restype=wintypes.HANDLE
            kernel.SetFileInformationByHandle.argtypes=[wintypes.HANDLE,ctypes.c_int,wintypes.LPVOID,wintypes.DWORD]
            kernel.CloseHandle.argtypes=[wintypes.HANDLE]
            for path,marker in ((replacement,b"SameTime"),(current,b"NewLabel")):
                with path.open("r+b") as dest: dest.write(marker)
                handle=kernel.CreateFileW(str(path),256,7,None,3,0,None)
                assert handle!=wintypes.HANDLE(-1).value
                times=(ctypes.c_longlong*5)(0,0,133444736000000000,133444736000000000,0)
                try: assert kernel.SetFileInformationByHandle(handle,0,times,ctypes.sizeof(times))
                finally: kernel.CloseHandle(handle)
            assert query(binary,current,["NewLabel"],"--search-index")[0]["offset"]==0
            shutil.copy2(replacement,current)
            assert query(binary,current,["SameTime"])[0]["offset"]==0
        for limit in (1, (1 << 64) - 1):
            bad = subprocess.run([binary, current, "--header", "--json-errors", f"--search-limit={limit}"],
                                 capture_output=True)
            assert bad.returncode == 2 and json.loads(bad.stderr)["error"]["message"] == "search options require --search"
        check_boundary_search(binary, Path(tmp))
        check_periodic_index(binary, Path(tmp), cache)
        check_localized_quick_queries(binary, Path(tmp))
        check_partial_directory(binary, Path(tmp))
        check_session_filter(binary,Path(tmp),cache)
        check_hot_literals(binary,Path(tmp))
        check_image_locations(binary,Path(tmp))
        # A long batch with a single change in the repeated prefix. Include a
        # hit starting inside a periodic window but changing only in its halo.
        record = "ab"*256
        words = [record[:i]+"b"+record[i+1:] for i in range(154,202,2)]
        data = bytearray(b"AB"*(5<<20))
        for at, w in [((4<<20)-100,words[0]),((9<<20)+2,words[-1])]:
            data[at:at+len(w)] = w.upper().encode()
        dense.write_bytes(data)
        for flags in (["--gpu=off"], ["--search-index"], []):
            rows=query(binary,dense,words,"--search-ignore-case",*flags)
            expected=[((4<<20)-100 + 154-i,word) for i,word in zip(range(154,202,2),words)]
            expected+=[((9<<20)+2 + 200-i,word) for i,word in zip(range(154,202,2),words)]
            assert [(r["offset"], r["needle"]) for r in rows]==sorted(expected),rows
        # Occasional varying IDs defeat exact whole-window repetition. The
        # only change from the repeated header is the last UTF-16 code unit,
        # outside the last complete vector. Keep case folding and hit order.
        words=[record[:i]+"a"+record[i+1:] for i in range(481,512,2)]
        data=bytearray(b"A\0B\0"*(1<<19))
        for pos in range(0,len(data),4096):
            field=f"{pos:08d}".encode("utf-16le")
            data[pos:pos+len(field)]=field
        data[-2:]=b"A\0"
        dense.write_bytes(data)
        rows=query(binary,dense,words,"--search-ignore-case","--gpu=off")
        assert [(r["offset"],r["encoding"],r["needle"]) for r in rows]==[(len(data)-1024,"utf16le",words[-1])],rows
        # Vary distinct byte pairs, tails, and encodings. Single-word searches
        # provide independent expected matches for the batched iterator.
        rng = random.Random(2309)
        payload = bytearray(rng.randbytes(65536))
        terms = ["QZ", "Qt", "qb", "qA", "r3", "Bx", "DU", "xB", "ǅk", "ÑJ", "测B", "😃k"]
        for i, w in enumerate(terms):
            for j, enc in enumerate(("utf-8", "utf-16le")):
                v = w.encode(enc)
                start = 31 + 1231*i + j*151
                payload[start:start+len(v)] = v
        dense.write_bytes(payload)
        for flags in ([], ["--search-ignore-case"]):
            batch = query(binary, dense, terms, *flags)
            individual = [r for w in terms for r in query(binary, dense, [w], *flags)]
            def hits(rows):
                return sorted((r["offset"], r["needle"], r["encoding"], r["context"]) for r in rows)
            assert hits(batch) == hits(individual)
        check_continuous_search(binary, Path(tmp) / "receipts.dat")
    print("[PASS] batch search filters, sparse boundaries, encoding, context and limits")


if __name__ == "__main__":
    main()
