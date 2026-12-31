"""CLI grammar, stable addresses, compact source maps and stream isolation."""
import json
import os
from pathlib import Path
import subprocess
import sys
import struct
import tempfile

from test_native_query import image, program
from test_native_elf import image as elf_image
from test_native_export_loop import exported, leaf

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"tools"))
from expand_session import expand


def packed_catalog(names):
    data = exported(leaf())
    struct.pack_into("<IIIIII", data,0x410,1,3,3,0x2040,0x2050,0x2060)
    for index, name in enumerate(names):
        struct.pack_into("<I", data,0x440+index*4,0x1000+index)
        struct.pack_into("<I", data,0x450+index*4,0x2080+index*32)
        struct.pack_into("<H", data,0x460+index*2,index)
        offset = 0x480+index*32
        data[offset:offset+len(name)+1] = name+b"\0"
    return data


def decode_delta(line):
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
    previous = int(line["at"], 16) if "at" in line else line["rva"]
    rows, row = [], []
    value = shift = 0
    for ch in line["src_delta"]:
        digit = alphabet.index(ch)
        value += (digit & 31) << shift
        if digit & 32:
            shift += 5
            continue
        if value == 0:
            assert not row
            rows.append([])
        else:
            sign, more = divmod(value - 1, 2)
            previous += -(sign // 2) - 1 if sign & 1 else sign // 2
            row.append(previous)
            if not more:
                rows.append(row)
                row = []
        shift = value = 0
    assert not row and not value and not shift
    assert len(rows) == len(line["text"].split("\n"))
    return rows


def check(exe, root):
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))
    pe = root / "查询.exe"
    pe.write_bytes(image())

    def run(*argv, stdin=None, status=0):
        result = subprocess.run([exe, *argv], input=stdin, capture_output=True, env=env, timeout=30)
        assert result.returncode == status, (argv, result.returncode, result.stdout[-500:], result.stderr)
        return result

    def stream(*commands, v2=True, compact=True, path=pe):
        mode = "--session" if compact else "--session=full"
        proc = run(path, mode, "--json" if v2 else "--json=v1", stdin=("\n".join(commands) + "\n").encode())
        result = list(map(json.loads, proc.stdout.splitlines()))
        assert len(result) == len(commands) and not proc.stderr, (commands, result, proc.stderr)
        return result

    registry = json.loads(run("--help=json").stdout)
    grammar = registry["commands"]
    names = [c["name"] for c in grammar]
    assert len(names) == len(set(names))
    assert {"list", "sort", "functions", "symbols", "switches", "exports", "region", "detail", "source-map", "budget"} <= set(names)
    assert registry["experimental"] == []
    removed = {"ghidra": "=entry", "report-lang": "=zh", "header-first": "", "json-v2": "",
               "json-errors": "", "session-compact": "", "decompile": "=entry", "function-asm": "=entry",
               "linear-asm": "=all", "search-in": "=.text", "search-next": "", "gpu": "=off"}
    assert not set(names).intersection(removed)
    for name, tail in removed.items():
        fail = run(pe, "--" + name + tail, "--json", status=2)
        assert not fail.stdout and "unknown" in json.loads(fail.stderr)["error"]["message"]
    for arg in ("--gpu", "--gpu=auto", "--gpu=on"):
        bad = run(pe, arg, "--json", status=2)
        assert not bad.stdout and "unknown" in json.loads(bad.stderr)["error"]["message"]
    for name in ("ghidra", "decompile", "function-asm", "linear-asm", "search-next", "search-in"):
        err, = stream(name + " entry")
        assert "unknown session command" in err["error"]["message"]
    session_grammar, detail = stream("help", "help xref")
    assert session_grammar["schema_version"] == detail["schema_version"] == "2.0"
    assert session_grammar["commands"] == [c for c in grammar if "session" in c]
    assert detail["commands"] == [c for c in grammar if c["name"] == "xref"]
    table = run("--help=commands").stdout.decode().replace("\r\n", "\n")
    assert table.splitlines() == ["  /  ".join(cmd[k] for k in ("option", "session") if k in cmd)
                                  for cmd in grammar]
    assert "--gpu" not in table
    docs = Path(__file__).resolve().parents[1] / "docs" / "CLI.md"
    contract = docs.read_text(encoding="utf-8").split("<!-- BEGIN DFA COMMANDS -->\n", 1)[1]
    assert contract.split("\n<!-- END DFA COMMANDS -->", 1)[0] == "```text\n" + table + "```"
    help_text = run("--help").stdout.decode()
    assert all("--" + name not in help_text for name in removed if name != "search-in")
    assert "--search-in=" not in help_text
    for entry in grammar:
        for key in ("option", "session"):
            if key in entry:
                assert entry[key] in table and entry[key] in help_text, (key, entry)

    elf = root / "program.elf"
    elf.write_bytes(elf_image())
    header = json.loads(run(pe, "--header", "--json").stdout)
    result = json.loads(run(pe, "--explain=entry", "--json=v2").stdout)
    assert result == json.loads(run(pe, "--explain=entry", "--json").stdout)
    assert header["at"] == result["lines"][0]["at"] == "0x1000"
    assert header["machine"] == json.loads(run(elf, "--header", "--json").stdout)["machine"] == "x86_64"
    assert result["next"] is None and result["schema_version"] == "2.0"
    assert json.loads(run(pe, "--header", "--detail=compact", "--json").stdout) == header
    assert json.loads(run(pe, "--header", "--detail=full", "--json").stdout)["at"] == header["at"]
    run(pe, "--header", "--source-map", "--json", status=2)
    run(pe, "--header=modules", "--detail=full", "--json", status=2)
    data = json.loads(run(pe, "--bytes=entry", "--native-limit=3", "--json").stdout)
    assert data["at"] == "0x1000" and data["next"]["at"].startswith("0x1003..")
    assert json.loads(run(pe, "--asm=entry", "--json=v1").stdout)["lines"][0]["rva"] == 0x1000
    default = json.loads(run(pe, "--session", stdin=b"explain entry\n").stdout)
    assert default == stream("explain entry")[0] and default["schema_version"] == "2.0"
    run(pe, "--session=refs", "--json=v1", stdin=b"", status=2)
    pages = (b"explain entry\nfunctions * 1\nnext\nasm entry 1\nbytes entry 4\n"
             b"explain detail=full entry\nexplain slice:back:entry,return\n"
             b"explain entry,entry\ncalls entry\nexplain entry\n")
    for switches in [(), ("--source-map=full",)]:
        standard = run(pe, "--session", *switches, stdin=pages)
        packed = run(pe, "--session=refs", *switches, stdin=pages)
        dec = list(map(json.loads, packed.stdout.splitlines()))
        assert any("view2" in response for response in dec) or switches, dec
        assert [expand(x) for x in reversed(dec)] == list(map(json.loads, standard.stdout.splitlines()))[::-1]
    assert expand({"view2": ["f   a\nb"]})["lines"][0] == {"at": "0xf", "text": "  a\nb"}
    packed_pe = root/"catalog-packed.dll"
    for last in (b"kernel32.dll!Baz", b"0!Baz"):
        packed_pe.write_bytes(packed_catalog([b"kernel32.dll!Foo", b"kernel32.dll!Bar", last]))
        record = json.loads(run(packed_pe, "--session=refs", stdin=b"exports * 4\n").stdout)
        assert ("dll" in record) == (last != b"0!Baz")
        assert record["view2"][1].startswith("+1 ")
        assert expand(record) == stream("exports * 4", path=packed_pe)[0]
    dictionary = {"view2": ["40 0!foo", "+999 0!bar", "1 0!baz"], "dll": ["abc.dll"]}
    assert expand(dictionary)["lines"][1] == {"at": hex(64+999), "text": "abc.dll!bar"}
    for invalid in ({"view2": ["+1 bad"]}, {"view2": ["1 x", "+1000 x"]},
                    {"view2": ["1 1!foo"], "dll": ["a.dll"]}, {"view2": ["ffffffff x", "+1 bad"]},
                    {"rows2": []}, {"view2": ["0x10 t"]},
                    {"view2": [], "coverage": {}}, {"view2": ["f"]}):
        try:
            expand(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    concise, expanded = stream("explain entry", "explain detail=full entry")
    rows = run(pe, "--session", "--detail=full", stdin=b"explain entry\nexplain detail=compact entry\n")
    assert list(map(json.loads, rows.stdout.splitlines())) == [expanded, concise]
    assert json.loads(run(pe, "--detail=full", "--json").stdout) == json.loads(
        run(pe, "--explain=entry", "--detail=full", "--json").stdout)
    for addr in ("entry", "func:entry", "section:.text", "linear:entry", "0x1000..0x1008", "all"):
        body = json.loads(run(pe, "--asm=" + addr, "--native-limit=2", "--json").stdout)
        assert body == stream("asm " + addr + " 2", compact=False)[0], addr
    for bad in ("--asm=func:", "--asm=section:entry", "--asm=section:all", "--asm=0x1000..",
                "--asm=func:0x1000..0x1004", "--asm=linear:", "--detail=other",
                "--asm=linear:all@0x1000", "--asm=linear:__text", "--asm=func:all", "--asm=section:L1000",
                "--source-map=compact", "--source-map=on", "--region=.rdata", "--session=invalid", "--search"):
        msg = run(pe, bad, "--json", status=2)
        assert not msg.stdout and json.loads(msg.stderr)["error"]["kind"] == "usage", bad
    run(pe, "--asm=entry", "--detail=full", "--json", status=2)
    run(pe, "--asm=func:entry", "--native-limit=all", "--json", status=2)
    run(pe, "--asm=0x1000..1008", "--json", status=2)
    run(pe, "--asm=func:entry,1008", "--json", status=2)
    run(pe, "--search", "a", "--region=.text", "--region=.rdata", "--json", status=2)
    for bad, implied in [("--unknown", "--session"), ("--asm=entry", "--source-map"),
                         ("--native-limit=0", "--asm=-")]:
        proc = run(pe, bad, implied, status=2)
        assert json.loads(proc.stderr)["error_schema_version"] == "2.0" and not proc.stdout

    # Recoverable stream errors occupy exactly one response. The next
    # request still runs and stderr stays free of duplicate responses.
    for mode, bad, good in [("--session=full", "bad", "asm entry 1"),
                            ("--session", "search   ", "asm entry 1"),
                            ("--asm=-", "nonsense", "entry"), ("--xref=-", "nonsense", "entry")]:
        code = 2 if mode.startswith("--session") else 3
        proc = run(pe, mode, "--json", stdin=f"{bad}\n{good}\n".encode())
        line, ok = map(json.loads, proc.stdout.splitlines())
        assert not proc.stderr and line["error_schema_version"] == "2.0" and line["error"]["line"] == 1
        assert line["error"]["code"] == code and "lines" in ok
    proc = run(pe, "--session", stdin=b"asm 1000\n\xff\n" + b"x"*65537 + b"\nasm entry 1\n")
    *errors, ok = map(json.loads, proc.stdout.splitlines())
    assert not proc.stderr and [e["error"]["line"] for e in errors] == [1, 2, 3]
    assert "accepted" in errors[0]["error"] and ok["lines"][0]["at"] == "0x1000"
    assert all(e["error_schema_version"] == "2.0" and not e["error"]["retryable"] for e in errors)
    assert json.loads(run(pe, "--json", "--asm=1000", status=2).stderr)["error"]["stage"] == "argument_parsing"
    assert json.loads(run(pe, "--json", "--asm=dec:4096").stdout)["lines"][0]["at"] == "0x1000"
    err = run(pe, "--json=v2", "--json=v1", status=2)
    assert "conflicting" in json.loads(err.stderr)["error"]["message"]
    for version in ("--json=v1", "--json"):
        for command, row, stage in (("--asm=func:entry,no_such_name", b"", "native"),
                                    ("--asm=func:-", b"entry,no_such_name\n", "batch"),
                                    ("--session", b"asm func:entry,no_such_name\n", "session")):
            partial = run(pe, version, command, stdin=row)
            batch = json.loads(partial.stdout)
            good, bad = batch["functions"]
            assert good["answer"]["lines"] and "error" in bad["answer"] and not partial.stderr
            if version == "--json":
                assert bad["answer"]["error"]["stage"] == stage and bad["answer"]["error"]["code"] == 3
                assert batch["coverage"]["status"] == "partial"
                assert "incomplete function in batch" in batch["coverage"]["unresolved"]

    catalog = root / "catalog.exe"
    catalog.write_bytes(program([b"\xc3", b"\x90\xc3", b"\x90\x90\xc3"])[0])
    first, second, original, jumps, symbols, exports = stream(
        "functions * 1", "next", "asm @sym:1 1", "switches * 2", "symbols", "exports", path=catalog)
    assert first["first_handle"] == "@sym:1" and first["next"] == {"skip": 1}
    assert second["first_handle"] == "@sym:2" and second["lines"][0]["at"] == "0x1010"
    assert original["lines"][0]["at"] == "0x1000"
    assert all("lines" in x for x in (jumps, symbols, exports))
    # Three identical two-way tables, optionally preceded by an open
    # indirect jump in another routine. Coverage must survive both kinds
    # of continuation, without leaking into a fresh scan.
    table = bytes.fromhex("89 c9 83 f9 01 77 10 4c 8d 05 12 00 00 00 49 63 04 88 "
                          "4c 01 c0 ff e0 c3 31 c0 c3 b0 01 c3 cc cc f8 ff ff ff fb ff ff ff")
    for prefix, expected in ((b"\xff\xe0", "partial"), (b"\xc3", "view")):
        catalog.write_bytes(program([prefix, table, table, table])[0])
        head, middle, last, whole, suffix = stream(
            "switches * 1", "next", "next", "switches * 5", "switches 0x1040", path=catalog)
        assert [row["at"] for row in whole["lines"]] == ["0x1025", "0x1055", "0x1085"]
        assert whole["lines"] == head["lines"] + middle["lines"] + last["lines"]
        assert suffix["coverage"]["status"] == "view"
        resumed = json.loads(run(catalog, "--switches=" + head["next"]["at"], "--json").stdout)
        assert resumed["lines"] == whole["lines"][1:]
        for page in (head, middle, last, whole, resumed):
            assert page["coverage"]["status"] == expected, page
    catalog.write_bytes(exported(leaf()))
    for verb in ("functions", "symbols", "exports"):
        by_name = json.loads(run(catalog, f"--{verb}=WaL", "--json").stdout)
        assert by_name["lines"] == [{"at": "0x1000", "text": "walk"}]
    site, instruction = stream("switches", "asm @sym:1 1", path=catalog)
    assert site["lines"][0]["at"] == instruction["lines"][0]["at"] == "0x1032"

    rows = stream("calls direct:entry", "not_a_command", "xref 0x1020 1&", "status", "asm @call:1 1",
                  "wait", "asm @ref:1 1", "calls direct:entry", "asm @call:1 1", "status")
    assert rows[0]["first_handle"] == "@call:1" and rows[1]["error"]["kind"] == "usage"
    assert rows[2]["pending"] == "xref" and rows[3]["xref"] in ("running", "ready")
    assert all(r["schema_version"] == "2.0" for r in rows if "error" not in r)
    assert rows[5]["first_handle"] == "@ref:1" and rows[7]["first_handle"] == "@call:2"
    assert rows[4] == rows[6] == rows[8] and rows[4]["lines"][0]["at"] == "0x1000"
    assert rows[9]["xref"] == "idle"
    idle_errors = stream("wait", "cancel", "unknown_pending_command", "unknown_cancelled_command")
    assert all(not row["error"]["retryable"] for row in idle_errors)
    # A data reference may be part of an expression on a later page or
    # even a later decoding window. Preserve the entire function view.
    for n, fp in ((26, False), (26, True), (2130, False), (10980, True)):
        data_site = root / f"selected-{n}-{fp}.exe"
        seq = bytes.fromhex("4883ec28") + bytes.fromhex("0f28c1 0f58c2" if fp else "83c009 6bd005") * n
        prefix = bytes.fromhex("f30f5805" if fp else "488d15")
        ip = 0x1000 + len(seq)
        disp = ip + len(prefix) + 4
        data, _ = program([seq + prefix + bytes(4) + bytes.fromhex("83c00b 83f033 4883c428 c3")])
        address = int.from_bytes(data[0x98+136:0x98+140], "little") + 2
        data[disp-0x1000+508:disp-0x1000+512] = (address-disp).to_bytes(4, "little")
        data_site.write_bytes(data)
        for compact in (False, True):
            direct = f"explain {ip:#x} 1"
            q = stream(direct, f"xref {address:#x} 1", "explain @1 1 source-map=full", "next",
                       "asm @ref:1 1", "explain @ref:1 3 source-map=delta", direct,
                       "explain @ref:1 1", "explain @ref:1 1 1", "explain entry 1 1",
                       f"explain call:{ip:#x} 1", "explain detail=full @ref:1 1 source-map", "next",
                path=data_site, compact=compact)
            assert q[0]["lines"] == q[6]["lines"] != q[7]["lines"], q
            assert q[1]["lines"][0]["at"] == q[4]["lines"][0]["at"] == hex(ip)
            selected = q[2]["lines"][0]
            assert selected["text"] == q[7]["lines"][0]["text"] and hex(ip) in selected["src"][0], q
            assert q[2]["next"]["skip"] > 1 and q[3]["lines"][0]["at"] == hex(disp), q
            assert any(ip in group for row in q[5]["lines"] for group in decode_delta(row)), q
            assert q[8]["lines"] == q[9]["lines"] and "error" in q[10], q
            assert hex(ip) in q[11]["lines"][0]["src"][0] and q[12]["lines"][0]["at"] == hex(disp), q[11:]

    # Computed ordinals differ when the compact view has grouped rows.
    # Match physical CALLs even after switching views and resuming a page.
    distinct = root / "call-coordinates.exe"
    pre = (bytes.fromhex("53 4883ec20 4889cb") + bytes.fromhex("83c009 6bd005") * 35 +
           bytes.fromhex("ba01000000 4889d9"))
    tail, callee = bytes.fromhex("83c007 4883c420 5b c3"), bytes.fromhex("8b01 03c2 c3")
    ip = 0x1000 + len(pre)
    _, (_, target) = program([pre + bytes(5) + tail, callee])
    rel = (target - ip - 5).to_bytes(4, "little")
    distinct.write_bytes(program([pre + b"\xe8" + rel + tail, callee])[0])
    for compact in (False, True):
        calls, focus, point, later, after = stream(
            "calls direct:entry", "explain @call:1 1 source-map", f"explain call:{ip:#x} 1 source-map",
            "explain detail=full @call:1 1 source-map", "next", path=distinct, compact=compact)
        assert calls["lines"][0]["at"] == hex(ip)
        assert focus["lines"] == point["lines"] and "edx=1" in focus["lines"][0]["text"], focus
        assert hex(ip) in later["lines"][0]["src"][0] and after["lines"][0]["at"] == hex(ip + 5), later

    # Reclaim old pages without recycling any previously advertised handle.
    rows = stream(*(["calls direct:entry"] * 35), "asm @call:1 1", "asm @call:35 1")
    assert "expired" in rows[-2]["error"]["message"] and rows[-1]["lines"][0]["at"] == "0x1000"
    rows = stream("xref 0x1020&", "xref 0x1020", "wait", "xref @1 6&", "cancel", "status", v2=False)
    assert "scope_ref" not in rows[2] and rows[1] == rows[2]
    assert rows[3]["pending"] == rows[4]["cancelled"] == "xref" and rows[5]["xref"] == "idle"

    # The same selection has the same address and context in every JSON v2
    # view. A section cannot borrow preview bytes from its predecessor.
    direct = json.loads(run(pe, "--search=hello", "--json").stdout)
    assert direct["coverage"] == {"status": "searched", "unresolved": []}
    capped = json.loads(run(pe, "--search=hello", "--search-limit=1", "--json").stdout)
    assert capped["limited"] and capped["coverage"] == {"status": "partial", "unresolved": ["match limit reached"]}
    scoped = json.loads(run(pe, "--search", "hello", "--region=.rdata", "--json").stdout)
    for compact in (True, False):
        rows = stream("search    hello", "search region=.rdata    hello", "search  ", "bytes @hit:1 5",
                      "search --  hello", compact=compact)
        for key in ("at", "offset", "rva", "va", "section", "encoding"):
            assert rows[0]["hits"][0][key] == rows[1]["hits"][0][key]
        clipped = rows[1]["hits"][0]
        assert clipped == {k: scoped["hits"][0][k] for k in clipped}
        assert clipped["context"].startswith("hello")
        hit = rows[0]["hits"][0]
        assert hit == {k: direct["hits"][0][k] for k in hit}
        assert hit["offset"] == "0x400" and hit["rva"] == "0x2000" and hit["at"] == "str:0x400"
        assert rows[2]["error"]["kind"] == "usage" and rows[3]["bytes"] == "68 65 6c 6c 6f"
        assert not rows[4]["hits"]
    assert json.loads(run(pe, "--search=no_match_here", "--json", status=1).stdout)["hits"] == []
    raw = root / "spaces.bin"
    raw.write_bytes(b"abc   xyz")
    assert stream("search --   xyz", path=raw)[0]["hits"][0]["offset"] == "0x4"
    mid = root / "middle.exe"
    mid.write_bytes(program([b"\x90\xb8abcd\xc3"])[0])
    found, asm, body = stream("search region=.text abcd", "asm @1 1", "explain @hit:1 1", path=mid)
    assert found["hits"][0]["rva"] == "0x1002"
    assert asm["lines"][0]["at"] == body["lines"][0]["at"] == "0x1001", (asm, body)
    for compact in (True, False):
        rows = stream("search region=.text abcd", "explain detail=full @1 1", "explain detail=full str:0x202 1", "asm @hit:1 1",
                      "next", "origin @hit:1,rax", "guards @hit:1", "bytes @hit:1 4", "asm off:0x202 1",
                      path=mid, compact=compact)
        assert rows[1]["lines"] == rows[2]["lines"] and rows[1]["lines"][0]["at"] == "0x1001"
        assert rows[3]["lines"][0]["at"] == "0x1001" and rows[4]["lines"][0]["at"] == "0x1006"
        assert all("hit +0x1002" in a["scope"] for a in rows[5:7])
        assert rows[7]["bytes"] == "61 62 63 64" and "error" in rows[8]

    # A pasted v1 decimal RVA stays guarded after more than eight unrelated
    # pages. Both explicit spellings remain available for ambiguous values.
    many = root / "many.exe"
    many.write_bytes(program([b"\x90" * 68000 + b"\xc3"])[0])
    for compact in (False, True):
        rows = stream("asm 0x2e60 1", *(f"asm 0x{0x1100+i:x} 1" for i in range(24)),
                      "asm 11872 1", "asm dec:11872 1", "asm 0x11872 1", v2=False, compact=compact, path=many)
        assert "ambiguous" in rows[-3]["error"]
        assert rows[-2]["lines"][0]["rva"] == 11872 and rows[-1]["lines"][0]["rva"] == 0x11872
        earlier = ("asm 0x1680 1", *(f"asm 0x{0x1200+i:x} 1" for i in range(512)))
        crossed = stream(*earlier, "fields 5760", "asm 0x5760 1", "asm dec:5760 1",
                         v2=False, compact=compact, path=many)
        assert "ambiguous" in crossed[-3]["error"], crossed[-3]
        assert [r["lines"][0]["rva"] for r in crossed[-2:]] == [0x5760, 0x1680]
    # Source-bearing regular v1 pages have the same hexadecimal script
    # semantics as ordinary asm once the current page has changed.
    regular = stream("explain entry 1", "asm 0x1100 1", "asm 4096 1", v2=False, compact=False, path=many)
    assert regular[-1]["lines"][0]["rva"] == 0x4096, regular
    bulk, tail = stream("asm 0x1000..0x111d1 all", "asm @66001 1", path=many)
    assert len(bulk["lines"]) == 66001 and not bulk["limited"]
    assert tail["lines"][0]["at"] == "0x111d0"
    batch = run(many, "--asm=-", "--native-limit=all", "--json", stdin=b"0x1000..0x111d1\n")
    assert json.loads(batch.stdout) == bulk
    for mode in ("--session=full", "--session"):
        proc = run(many, mode, "--native-limit=all", "--json",
                   stdin=b"asm 0x1000..0x2050\nasm 0x1000..0x2050 3\nnext\nasm entry\n")
        full, first, second, regular = map(json.loads, proc.stdout.splitlines())
        assert len(full["lines"]) == 0x1050 and not full["limited"]
        assert first["lines"] + second["lines"] == full["lines"][:6] and second["limited"]
        assert len(regular["lines"]) == 12

    arithmetic = root / "arithmetic.exe"
    arithmetic.write_bytes(program([bytes.fromhex("8bc1 03c2 83c007 6bc00b c3")])[0])
    for v2 in (False, True):
        rows = stream("explain detail=full entry source-map", "source-map delta", "explain detail=full entry",
                      "explain detail=full entry source-map=off", "explain detail=full entry 1", "next source-map=full",
                      "source-map off", "next", path=arithmetic, v2=v2)
        assert len(rows[0]["lines"]) == len(rows[2]["lines"]) > 0
        for mapped, packed in zip(rows[0]["lines"], rows[2]["lines"]):
            expected = [[int(n, 16) if v2 else n for n in pcs] for pcs in mapped["src"]]
            assert decode_delta(packed) == expected
        assert rows[1]["source_map"] == "delta" and rows[6]["source_map"] == "off"
        assert "src_delta" in rows[4]["lines"][0] and "src" in rows[5]["lines"][0]
        for result in (rows[3], rows[7]):
            assert all("src_delta" not in line and "src" not in line for line in result["lines"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
    print("PASS CLI grammar, handles, errors, complete listings and instruction origins")
