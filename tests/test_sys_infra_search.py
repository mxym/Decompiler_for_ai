"""Search byte order, Unicode folding, boundary proofs and parallel ordering."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image


def check(exe, root):
    path = root / "spelling.bin"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def invoke(options, commands=None, workers=None):
        extra = {} if workers is None else {"DFA_SEARCH_THREADS": str(workers)}
        argv = [exe, path, *options]
        if commands:
            argv.append("--session=full")
            if "--json=v2" not in options:
                argv.append("--json=v1")
        result = subprocess.run(argv, capture_output=True, timeout=45, env=dict(env, **extra),
                                input=("\n".join(commands) + "\n").encode() if commands else None)
        assert result.returncode in ((0,) if commands else (0, 1)), (argv, result.stderr[:500])
        return result.stdout

    def standalone(*words, options=(), workers=None):
        data = invoke([*("--search=" + word for word in words), "--json=v1", *options],
                      workers=workers)
        return list(map(json.loads, data.splitlines()))

    def session(*commands, options=()):
        data = invoke(options, commands)
        replies = list(map(json.loads, data.splitlines()))
        assert len(replies) == len(commands) and all("error" not in p for p in replies), replies
        return replies

    def compare(word, expected, options=()):
        rows = standalone(word, options=options)
        views, = session("search " + word, options=options)
        for hits in (rows, views["hits"]):
            actual = [(item["offset"], item["encoding"]) for item in hits]
            assert actual == expected, (word, expected, hits)
        for row in rows:
            assert word.casefold() in row["context"].casefold(), row

    # Both zero-adjacent byte spans are possible. A changed range endpoint
    # can remove one. Cached outer queries cannot force the old byte order.
    path.write_bytes(b"\0A\0B\0")
    compare("AB", [(1, "utf16le")])
    compare("AB", [(1, "utf16le")], ("--search-encoding=utf16le",))
    compare("AB", [(0, "utf16be")], ("--search-encoding=utf16be",))
    full, be, le = session("search AB", "search region=0..4 AB", "search region=1..5 AB")
    assert [(page["hits"][0]["offset"], page["hits"][0]["encoding"]) for page in (full, be, le)] == [
        (1, "utf16le"), (0, "utf16be"), (1, "utf16le")]
    # At a shared payload the longer word can begin a byte earlier than
    # a shorter one. Match the ordered merge of the individual searches
    # even if the caller stops at exactly the first physical hit.
    path.write_bytes(b".\0A\0B\0C...." + "ABé".encode("utf-16-be") + "..AbÉ..".encode())
    for group in (["AB", "ABC"], ["A", "AB", "ABC", "ABé"] + [f"missing{i}" for i in range(12)]):
        expected = sorted((row for word in group for row in standalone(word)), key=lambda row: row["offset"])
        assert (expected[0]["offset"], expected[0]["needle"]) == (1, "ABC")
        assert standalone(*group) == expected
        assert standalone(*group, options=("--search-limit=1",)) == expected[:1]
    # Interleave a Unicode-folded word with the fixed-length batch. There
    # are ties at both a wide and a narrow start, in both keyword orders.
    fold = ("--search-ignore-case",)
    for group in (["AB", "ABé"], ["ABé", "AB"]):
        expected = sorted((row for word in group for row in standalone(word, options=fold)),
                          key=lambda row: row["offset"])
        batch = [*group, *(f"absent-{i}" for i in range(12))]
        assert standalone(*batch, options=fold) == expected
        assert standalone(*batch, options=(*fold, "--search-limit=2")) == expected[:2]
    for order, bom, codec in [("utf16be", b"\xfe\xff", "utf-16-be"), ("utf16le", b"\xff\xfe", "utf-16-le")]:
        path.write_bytes(bom + "ByteOrder".encode(codec) + bytes(10))
        compare("Order", [(10, order)])
        path.write_bytes(b"." * 37 + "ByteOrder".encode(codec) + b".")
        compare("ByteOrder", [(37, order)])
        path.write_bytes(b"." + bytes(40) + "ByteOrder".encode(codec) + bytes(40) + b".")
        compare("ByteOrder", [(41, order)])
        # These code units have equal high and low bytes. Only the BOM
        # identifies their byte order even at the exact same offset.
        path.write_bytes(bom + "前乎桨后".encode(codec))
        compare("乎桨", [(4, order)])
        head = "\u5500" if codec.endswith("le") else "\u0055"
        path.write_bytes(bom + (head+"啕啕啕后").encode(codec))
        compare("啕啕", [(4, order)])

    # A BOM remains relevant beyond the context window. Removing it in a
    # nested selection can change the only reported byte span.
    raw = b"\xfe\xff" + ("a" * 600 + "clip" + "b" * 600).encode("utf-16-be")
    path.write_bytes(raw)
    full, clipped, again = session("search clip", f"search region=2..{len(raw):x} clip", "search clip")
    assert full == again and full["hits"][0]["offset"] == 1202
    assert full["hits"][0]["encoding"] == "utf16be"
    assert clipped["hits"][0]["encoding"] == "utf16le" and clipped["hits"][0]["offset"] == 1203

    for upper, lower in [("ПРИВЕТ", "привет"), ("CAFÉ", "café"), ("ÜBER", "über"),
                         ("ΣΊΓΜΑΣ", "σίγΜας"), ("ẞTRAẞE", "ßtraße"), ("𐐀UNIT", "𐐨unit"),
                         ("猫K", "猫k"), ("日ſ", "日s"), ("K猫ſẞ", "k猫sß")]:
        raw = bytearray(b"~" * 29)
        expected = []
        for name, codec in [("utf8", "utf-8"), ("utf16le", "utf-16-le"), ("utf16be", "utf-16-be")]:
            expected.append((len(raw), name))
            raw += upper.encode(codec) + b"~" * 17
        path.write_bytes(raw)
        compare(lower, expected, fold)
        compare(lower, expected[1:2], (*fold, "--search-encoding=utf16le"))
        compare(lower, expected[-1:], (*fold, "--search-encoding=utf16be"))

    # Scalar-aware folding does not fold ASCII-looking bytes inside an
    # unrelated code point. Also reject malformed pairs and overlong UTF-8.
    path.write_bytes("䄀".encode("utf-16le"))
    compare("愀", [], fold)
    path.write_bytes(("š" * 150 + "Ł" * 150).encode("utf-16-le"))
    compare("Ł" * 150, [(300, "utf16le")], fold)
    path.write_bytes(b"\xc0\xa0" + bytes.fromhex("d8 01 00 61") + b"\xff\xff")
    assert not standalone("𐐨", options=fold)

    # These characters have low bytes 0x41 and 0x61. A dense bucket
    # passes the folded byte tests before exact UTF-16 verification.
    # Check that switching to independent searches preserves the first
    # hit, ties, mixed scalar widths and a limit inside the tied group.
    records = [("乡" * (128 - i)) + "乁" + ("乡" * (128 + i)) for i in range(8)]
    records += [records[0] + "乡", records[0] + "乡乡"]
    blob = bytearray(b".")
    for codec in ("utf-16-be", "utf-16-le"):
        blob.extend(("乡" * 12000 + "乁" + "乡" * 4096).encode(codec))
        blob.extend("..ÜBER..".encode())
    path.write_bytes(blob)
    for group in [records, ["über", *records]]:
        expected = sorted((r for term in group for r in standalone(term, options=fold)), key=lambda r: r["offset"])
        assert expected[0]["offset"] == expected[2]["offset"]
        assert standalone(*group, options=fold) == expected
        assert standalone(*group, options=(*fold, "--search-limit=2")) == expected[:2]

    # The file offset, BE string start and code reader must remain linked.
    pe = image()
    text = "订单入口\0".encode("utf-16be")
    pe[0x420:0x420 + len(text)] = text
    pe[0x200:0x208] = bytes.fromhex("48 8d 05") + struct.pack("<i", 0x2020 - 0x1007) + b"\xc3"
    path.write_bytes(pe)
    assert standalone("入口")[0]["at"] == "bstr:0x424"
    hits, refs, code = session("search 入口", "xref @hit:1", "asm @ref:1 1", options=("--json=v2",))
    assert hits["hits"][0]["at"] == "bstr:0x424" and hits["hits"][0]["context"] == "订单入口", hits
    assert "string start +0x2020" in refs["lines"][0]["text"], refs
    assert code["lines"][0]["at"] == "0x1000"

    # A saved filter can be checked after the first page. Prefix hits
    # must not repeat when the authenticated pass starts at offset zero.
    quick = "EarlyReply"
    positions = [71, 2048, (9 << 20) - 1]
    with path.open("wb") as output:
        output.write(b"." * (10 << 20))
        for at, codec in zip(positions, ["ascii", "utf-16-be", "utf-16-le"]):
            output.seek(at)
            output.write(quick.encode(codec))
    indexed = standalone(quick, options=("--search-index",))
    assert [row["offset"] for row in indexed] == positions
    assert standalone(quick, options=("--search-index",)) == indexed
    for n in (1, 2, 3, 4):
        assert standalone(quick, options=(f"--search-limit={n}",)) == indexed[:n]
    pages = session("search region=0..1900 " + quick, "search " + quick, "next", "next",
                    "next", options=("--native-limit=1",))
    assert [[h["offset"] for h in page["hits"]] for page in pages] == [[71], [71], [2048], [positions[2]], []]

    # Cross many CPU reader boundaries, including the overlap reserved
    # for a long pattern.
    step = 1 << 20
    size = 65 * step + 17
    needle = "tile-boundary-order"
    long = "q" * 2050 + "x" + "q" * 2045
    folded = "über"
    marks = [
        (step // 2 - 3, needle.encode(), "ascii"),
        (step - 3, needle.encode("utf-16-be"), "utf16be"),
        (2 * step - 5, needle.encode("utf-16-le"), "utf16le"),
        (4 * step - 10, long.encode(), "ascii"),
        (8 * step - 7, needle.encode(), "ascii"),
        (11 * step - 4, "ÜBER".encode("utf-16-be"), "utf16be"),
        (18 * step - 5, "ÜBER".encode(), "utf8"),
        (size - len(needle), needle.encode(), "ascii"),
    ]
    with path.open("wb") as output:
        block = b"." * step
        for _ in range(65):
            output.write(block)
        output.write(b"." * 17)
        for at, raw, _ in marks:
            output.seek(at)
            output.write(raw)
    expected = [(at, name) for at, _, name in marks]
    options = [*fold, "--search-index"]
    indexed = standalone(needle, long, folded, options=options)
    assert [(row["offset"], row["encoding"]) for row in indexed] == expected, indexed
    assert standalone(needle, long, folded, options=fold) == indexed

    # Use a second cache root for a real full scan after checking the index.
    env["DFA_CACHE"] = str(root / "stream-cache")
    for workers in (1, 4, 16):
        assert standalone(needle, long, folded, options=fold, workers=workers) == indexed
    assert standalone("never-present-in-tile") == []
    many = [needle, long] + [f"not-present-{n}" for n in range(17)]
    reference = standalone(*many)
    assert [item["offset"] for item in reference] == [at for at, _, _ in marks if not (9 * step <= at < 19 * step)]
    # The unaligned range begins on the first hit and cuts the final one.
    # Multiple readers must still return physical offsets, clipped context
    # and the same early-stop boundary as a single sequential reader.
    selected = (f"--region={marks[0][0]:x}..{size - 1:x}",)
    clipped = standalone(*many, options=selected, workers=1)
    assert [row["offset"] for row in clipped] == [row["offset"] for row in reference[:-1]]
    assert clipped[0]["context"].startswith(needle)
    assert standalone(*many, options=selected, workers=16) == clipped
    assert standalone(*many, options=(*selected, "--search-limit=2"), workers=16) == clipped[:2]
    assert standalone(needle, long, folded, options=(*selected, *fold), workers=16) == standalone(
        needle, long, folded, options=(*selected, *fold), workers=1)
    # Dense matches on multiple windows must survive the merge. An
    # unaligned match crosses a reader seam between the dense runs.
    token = b"queue-token-791"
    batch = (token.decode(), "absent-queue-word")
    for count in (4095, 4096, 4097):
        left = count // 2
        sites = [(step + 65536, left), (5 * step - 5, 1), (6 * step + 65536, count - left - 1)]
        with path.open("r+b") as output:
            for at, n in sites:
                output.seek(at)
                output.write(token * n)
        expected = standalone(*batch, workers=1)
        offsets = [at + i * len(token) for at, n in sites for i in range(n)]
        assert [row["offset"] for row in expected] == offsets
        assert standalone(*batch, workers=16) == expected
        assert standalone(*batch, options=("--search-limit=2",), workers=16) == expected[:2]

    # Equal tiles and equal right halos, but only the second tile has a
    # preceding zero. The first partial wide payload must not suppress it.
    tile = 16 * step
    word = "WindowSpelling"
    payload = word.encode("utf-16-be")[1:]
    with path.open("wb") as output:
        output.write(b"." * tile)
        for _ in range(2):
            output.write(payload + b"." * (tile - len(payload) - 1) + b"\0")
        output.write(payload + b"." * 255)
    commands = ["search " + word, "next"]
    golden = session(*commands)
    assert [r["hits"] for r in golden] == [
        [{"offset": end - 1, "encoding": "utf16be"}] for end in (tile * 2, tile * 3)]

    # The shared ASCII payload starts one byte after a BE start. It can
    # land in the next 1 MiB page or the next I/O wave. Neither a learned
    # printable filter nor the saved result can require an extra zero.
    env["DFA_CACHE"] = str(root / "be-learn-cache")
    large = 130 * step
    edge = "PageEdge"
    places = [step - 1, step + 100, 2 * step - 1, 10 * step - 1, 10 * step + 20, large - 16]
    with path.open("wb") as output:
        for _ in range(130):
            output.write(block)
        for pos in places:
            output.seek(pos)
            output.write(edge.encode("utf-16-be"))
        output.seek(65 * step - 4)
        output.write("ABC".encode("utf-16-be"))
    commands = ["search " + edge] + ["next"] * 5
    expected = [[places[0]], places[1:3], [places[3]], [places[4]], [places[5]], []]
    replies = session("search missing-edge", *(commands * 2), "search xxx", "search ABC",
                      options=("--native-limit=8",))
    assert not replies[0]["hits"] and not replies[-2]["hits"]
    actual = [[row["offset"] for row in page["hits"]] for page in replies[1:-2]]
    assert actual == expected * 2, actual
    assert all(row["encoding"] == "utf16be" for page in replies for row in page["hits"])
    assert replies[-1]["hits"][0]["offset"] == 65 * step - 4
    singles = session(*commands, "next", options=("--native-limit=1",))
    assert [[h["offset"] for h in p["hits"]] for p in singles] == [[pos] for pos in places] + [[]]

    if os.name == "nt":
        # A matching byte range advertised by a stale but structurally
        # valid filter cannot rule out earlier occurrences. Force the old
        # bytes into the new cache slot even on volumes with a change ID.
        cache = root / "nearby-cache"
        env["DFA_CACHE"] = str(cache)
        word = "NearbyLabel"
        early, original = step // 2 + 5, step + 101
        with path.open("wb") as output:
            for _ in range(12):
                output.write(block)
            output.seek(original)
            output.write(word.encode())
        assert [r["offset"] for r in standalone(word, options=("--search-index",))] == [original]
        old, = [p.read_bytes() for p in cache.rglob("*.qix")]
        with path.open("r+b") as output:
            output.seek(early)
            output.write(word.encode("utf-16-be"))
        assert [r["offset"] for r in standalone(word, options=("--search-index",))] == [early, original]
        for slot in cache.rglob("*.qix"):
            slot.write_bytes(old)
        pages = session("search " + word, "next", "next", options=("--native-limit=1",))
        assert [[r["offset"] for r in page["hits"]] for page in pages] == [[early], [original], []]

        # The writer predates the session, so there is no stable read
        # lease. Cached results and learned absences cannot suppress a new
        # spelling between interactive requests.
        for size in (step, 12 * step):
            offset = size - 53
            with path.open("w+b") as output:
                for _ in range(size // step):
                    output.write(block)
                output.seek(offset)
                output.write(b"InitialLabel")
                output.flush()
                with subprocess.Popen([exe, path, "--json=v1", "--session=full"], stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, env=env) as proc:
                    def find(word):
                        proc.stdin.write(("search " + word + "\n").encode())
                        proc.stdin.flush()
                        row = json.loads(proc.stdout.readline())
                        return [item["offset"] for item in row["hits"]]
                    assert find("InitialLabel") == [offset]
                    assert find("UpdatedLabel") == []
                    output.seek(offset)
                    output.write(b"UpdatedLabel")
                    output.flush()
                    os.fsync(output.fileno())
                    assert find("InitialLabel") == []
                    assert find("UpdatedLabel") == [offset]
                    assert find("datedLabel") == [offset + 2]
                    proc.stdin.close()
                    assert proc.wait(timeout=15) == 0


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
    print("PASS UTF-16 byte order, Unicode simple fold and ordered search waves")
