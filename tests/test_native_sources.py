"""Check opt-in instruction sets against independently chosen PE64 offsets."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_query import program
from test_native_switch_closure import emit, fixture


def image(code):
    return program([bytes.fromhex(code)])[0]


def with_call(code):
    data = fixture()
    emit(data, 0, code)
    emit(data, 0xd0, "8d4107 c3")
    return data


def check(exe, root):
    path = root / "rows.exe"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def read(*args, stdin=None):
        return subprocess.check_output([exe, path, "--gpu=off", *args], input=stdin,
                                       timeout=20, env=env)

    def inspect(data, queries, compact=False, extra=()):
        path.write_bytes(data)
        mode = "--session-compact" if compact else "--session"
        commands = ("\n".join(queries)+"\n").encode()
        plain = read(mode, *extra, stdin=commands).splitlines()
        tagged = read(mode, *extra, "--source-map", stdin=commands).splitlines()
        assert len(queries) == len(plain) == len(tagged)
        result = []
        for query, a, b in zip(queries, plain, tagged):
            out = json.loads(b)
            assert not out.get("error"), (query, out)
            rows = []
            for line in out["lines"]:
                if "src" not in line:
                    assert query.startswith("function-asm "), (query, line)
                    continue
                src = line.pop("src")
                assert len(src) == len(line["text"].split("\n")), (query, line)
                for group in src:
                    assert group == sorted(set(group)), group
                    rows.append([pc-0x1000 for pc in group])
            # Mapping cannot change layout, page limits or session state.
            assert out == json.loads(a), (query, out, a)
            result.append(rows)
        return result

    # The short assembly view keeps individual addresses. The detailed
    # view folds arithmetic, but never maps its synthesized braces.
    brief, full, raw = inspect(image("8d4107 c3"),
                               ["explain entry", "decompile entry", "function-asm entry"])
    assert (brief, full, raw) == ([[0], [3]], [[], [0, 3], []], [])
    expr = image("8bc1 03c2 83c007 6bc00b c3")
    pcs = [0, 2, 4, 7, 10]
    note = root / "notes.dfa"
    note.write_text("1004 ; arithmetic\n", encoding="utf-8")
    for extra in ((), (f"--project={note}",)):
        first, middle, last, compact, full = inspect(
            expr, ["decompile entry 1", "next", "next", "explain entry", "decompile entry"],
            compact=True, extra=extra)
        assert first+middle+last == full == [[], pcs, []] and compact == [pcs]
    # Standalone mapping implies JSON and accepts the default entry.
    direct = json.loads(read("--source-map"))
    assert direct == json.loads(read("--explain=entry", "--source-map"))
    assert direct["lines"][0]["src"] == [[0x1000+n for n in pcs]]
    bad = subprocess.run([exe, path, "--source-map", "--asm=entry"], env=env,
                         capture_output=True, timeout=20)
    assert bad.returncode == 2 and b"--source-map" in bad.stderr

    # A call folded into a predicate has two argument writes and a
    # condition. The explicit call selector must locate this same row.
    data = with_call("4883ec28 b902000000 ba03000000 e8bd000000 85c0 7405 b803000000 4883c428 c3")
    brief, full, site, tail = inspect(data, ["explain entry", "decompile entry",
                                            "explain call:100e 1", "next"], compact=True)
    assert brief == site+tail == [[4, 9, 14, 19, 21, 23], [32]]
    assert full == [[0], [4, 9, 14], [19, 21, 23], [28], [32]]
    delayed = with_call("4883ec28 39d1 4189c8 7305 e8c0000000 4883c428 c3")
    # MOV lies between CMP and Jcc, but does not produce the flags.
    assert inspect(delayed, ["explain entry"]) == [[[6], [4, 9, 11], [20]]]

    short = image("85c9 7406 85d2 7402 8901 c3")
    brief, full = inspect(short, ["explain entry", "decompile entry"])
    assert brief == full == [[0, 2, 4, 6, 8], [10]]
    repeated = image("85c9 7409 8911 4539c8 740a eb0d 895108 4539c8 7505 894104 eb03 895108 c3")
    brief, full = inspect(repeated, ["explain entry", "decompile entry"])
    assert [6, 9, 16, 19] in brief and [6, 9] in full and [16, 19] in full
    loop = image("31c0 85d2 7407 03c1 83ea01 73f9 c3")
    assert inspect(loop, ["explain entry"]) == [[[0], [2, 4], [], [6], [8, 11], [], [13]]]

    # Materialized reads, a shared early exit and a later predicate.
    leaf = image("4885c9 7408 8b4104 85c0 7401 c3 31c0 c3")
    brief, full = inspect(leaf, ["explain entry", "decompile entry"])
    assert brief == full == [[0, 3, 13, 15], [5], [8, 10, 12, 13, 15]]
    # Both arms set EAX to 1. One result is a single folded return,
    # the other adds 3 after the join in the scalar graph.
    arms = bytes.fromhex("55 4889e5 48894d10 48837d1000 7507 b801000000 eb05 b801000000")
    data, (entry, a, b) = program([b"\xc3", arms+b"\x5d\xc3", arms+bytes.fromhex("83c003 5dc3")])
    first, second = inspect(data, [f"explain {a:x}", f"decompile {b:x}"])
    assert first == [[a-entry+n for n in (4, 8, 13, 15, 22, 28)]], first
    assert second == [[b-entry+n for n in (8, 13, 15, 22, 27, 31)]], second

    # Two decoded-window boundaries in one function. A skipped window
    # contributes no addresses to the next visible page.
    data, _ = program([bytes.fromhex("8901")*8221+b"\xc3"])
    pages = inspect(data, ["decompile entry 5 4094", "next", "decompile entry 5 8190",
                           "explain entry 3 4095"])
    for page, start, count in zip(pages, [4094, 4099, 8190, 4095], [5, 5, 5, 3]):
        assert page == [[2*i] for i in range(start, start+count)], page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
