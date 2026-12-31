"""Cross-view trust boundaries. Inspect synthetic bytes only."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image, program
from test_native_elf import image as elf_image
from test_sys_infra_cli import decode_delta


def check(exe, root):
    sample = root / "example.exe"

    def run(*options, code=0, commands=None):
        args = [exe, sample, "--json", *options]
        p = subprocess.run(args, capture_output=True, timeout=30, input=commands)
        assert p.returncode == code, (args, p.stdout, p.stderr)
        if commands is not None:
            return list(map(json.loads, p.stdout.splitlines()))
        return json.loads(p.stdout or p.stderr)

    def put(*bodies):
        sample.write_bytes(program(list(map(bytes.fromhex, bodies)))[0])

    for routine, callee, reason in (
        ("50 c3", "c3", "stack-written RET"),
        ("e8 00000000 48830424 0a c3", "c3", "stack-written RET"),
        ("e8 0b000000 c3", "fc 58 c3", "callee pops return"),
        ("e8 0b000000 c3", "41 59 c3", "callee pops return"),
        ("e8 0b000000 c3", "53 5b c3", None),
        ("50 58 c3", "c3", None),
        ("e8 00000000 58 c3", "c3", None),
    ):
        put(routine, callee)
        for command in ("--calls=entry", "--explain=entry", "--list=summary:entry"):
            report = run(command)
            gaps = report["coverage"]["unresolved"]
            if reason:
                assert any(reason in gap for gap in gaps), (routine, command, report)
            else:
                assert not any("return" in gap.lower() for gap in gaps), report

    put("eb 0e", "c3")
    assert run("--calls=entry")["lines"] == [{"at": "0x1000", "text": "tail +0x1010"}]
    assert not run("--calls=direct:entry")["lines"]
    assert "calls=1" in run("--list=summary:entry")["lines"][0]["text"]
    put("53 5b eb 0c", "c3")
    assert run("--calls=entry")["lines"][0]["text"] == "tail +0x1010"
    for unsafe in ("53 eb 0d", "48 89 04 24 eb 0a", "85 c9 74 01 53 eb 09"):
        put(unsafe, "c3")
        row = run("--calls=entry")
        assert not row["lines"] and row["coverage"]["unresolved"], (unsafe, row)
        card = run("--list=summary:entry")
        assert "calls=0" in card["lines"][0]["text"] and card["coverage"]["unresolved"], card
    put("eb 00 90 c3", "c3")
    assert not run("--calls=entry")["lines"]
    put("eb 0f", "90 c3")
    unknown = run("--calls=entry")
    assert not unknown["lines"] and unknown["coverage"]["unresolved"], unknown

    sample.write_bytes(image())
    project = root / "annotated.dfa"
    file_arg = "--project=" + str(project)
    err = run(file_arg, "--explain=entry", code=3)["error"]
    assert err["path"] == str(project) and err["stage"] == "project"
    project.write_text("1000 i32 run(u64 value) ; start here\n1005 ; at lea\n", encoding="utf8")
    row = run(file_arg, "--explain=entry")
    text = "\n".join(line["text"] for line in row["lines"])
    assert '"hello"' in text and text.count("at lea") == text.count("start here") == 1, row
    assert "i32 run" in row["scope"]
    help_row, = run("--session", commands=b"help project\n")
    assert ".dfa" in json.dumps(help_row), help_row

    # The taken arm comes before the test in physical order. A project
    # note must stay on that arm after loop recovery, even on page two.
    put("85 c9 75 08 eb 12 89 02 85 c9 74 0c 45 85 c0 74 f5 89 42 08 ff c9 75 f4 89 42 0c c3")
    project.write_text("1006 ; update only\n", encoding="utf8")
    plain = run("--explain=entry", "--native-limit=60")
    marked = run(file_arg, "--explain=entry", "--native-limit=60")
    body = "\n".join(x["text"] for x in marked["lines"])
    assert body.count("// update only") == 1 and "[rdx]=eax // update only" in body, marked
    for rendered in (body, "\n".join(x["text"] for x in plain["lines"])):
        assert "while (" in rendered and "goto" not in rendered, rendered
        assert rendered.index("if (!r8d)") < rendered.index("[rdx]=eax") < rendered.index("[rdx+$8]=eax")
        assert rendered.count("[rdx]=eax") == 1 and rendered.endswith("[rdx+$c]=eax\nret"), rendered
    note_line = body[:body.index("// update only")].count("\n")
    page = run(file_arg, "--explain=entry", "--native-limit=1", f"--native-skip={note_line}")
    assert page["lines"][0]["at"] == "0x1006" and "// update only" in page["lines"][0]["text"]

    put("4883c001 " * 120 + "c3", "c3")
    opts = ["--native-skip=20", "--native-limit=10", "--explain=entry"]
    folded = run(*opts)
    full = run(*opts, "--detail=full")
    assert folded["lines"] and folded["lines"] == full["lines"] and "detail=full" in folded["scope"], folded
    assert folded["next"] == full["next"] == {"skip": 30}

    def source_rows():
        view = ["--explain=entry", "--detail=full", "--native-limit=80"]
        rows = run(*view, "--source-map=full")["lines"]
        delta = run(*view, "--source-map=delta")["lines"]
        assert len(rows) == len(delta)
        coords = []
        for a, b in zip(rows, delta):
            assert a["text"] == b["text"] and len(a["text"].splitlines()) == len(a["src"]) <= 16
            physical = [[int(ip, 16) for ip in slot] for slot in a["src"]]
            assert decode_delta(b) == physical
            coords.extend(physical)
        return rows, coords

    # Each pair of additions now shares one row. Both PCs must survive
    # in order, including across packed groups, up to the final RET.
    _, coords = source_rows()
    assert coords == [[0x1000 + 8*i, 0x1004 + 8*i] for i in range(60)] + [[0x11e0]]
    assert not run("--native-skip=61", "--explain=entry")["lines"]

    # Observable stores keep the original 80 single-PC pagination check.
    put("48894308 " * 120 + "c3", "c3")
    rows, coords = source_rows()
    assert len(rows) >= 5
    assert coords == [[0x1000 + 4*i] for i in range(80)]
    assert not run("--native-skip=121", "--explain=entry")["lines"]
    first, second, summary = run("--session=full", commands=b"list functions,sort=size 1\nnext\nlist summary:@sym:1\n")
    assert first["lines"] + second["lines"] == run("--list=functions", "--sort=size")["lines"]
    assert "Win64" in summary["lines"][0]["text"] and summary["lines"][0]["at"] == "0x1000"
    run("--sort=size", "--calls=entry", code=2)
    run("--list=imports", "--sort=switches", code=2)

    # Absent PT_LOAD data can be inspected as file bytes only. An
    # executable section or an overlapping declaration is not evidence.
    data = elf_image(0)
    struct.pack_into("<H", data, 56, 2)
    sample.write_bytes(data)
    raw = run("--bytes=0x2000")
    assert raw["bytes"] == "55 53 44 00" and raw["coverage"]["status"] == "partial", raw
    run("--explain=0x2000", code=3)
    for other in (False, True):
        altered = data[:]
        if other:
            altered[0x7C0:0x800] = data[0x780:0x7C0]
        else:
            struct.pack_into("<Q", altered, 0x788, 6)
        sample.write_bytes(altered)
        run("--bytes=0x2000", code=3)
    struct.pack_into("<Q", data, 40, len(data)+1)
    sample.write_bytes(data)
    assert "invalid_shdr" in run("--header")["triage"]["flags"]

    # A suggestive name or a lone magic prefix does not identify a packer.
    data = image()
    data[0x188:0x190] = b"UPX0\0\0\0\0"
    sample.write_bytes(data + b"PK\x03\x04NODE_SEA_FUSE_")
    flags = run("--header")["triage"]["flags"]
    assert not {"zip_overlay", "node_sea_marker", "upx_like_layout"}.intersection(flags)
    overlay = b"PK\x03\x04NODE_SEA_FUSE_xNODE_SEA_BLOBPK\x05\x06MEI\x0c\x0b\x0a\x0b\x0e" + bytes(80)
    sample.write_bytes(data + overlay)
    triage = run("--header")["triage"]
    assert triage["overlay_bytes"] == len(overlay), triage
    assert {"zip_overlay", "node_sea_marker", "pyinstaller_cookie"} <= set(triage["flags"]), triage


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="dfa-e0-contract-") as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
