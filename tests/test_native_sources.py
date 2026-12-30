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
        return subprocess.check_output([exe, path, "--json=v1", "--gpu=off", *args], input=stdin,
                                       timeout=20, env=env)

    def inspect(data, queries, compact=False, extra=()):
        path.write_bytes(data)
        mode = "--session" if compact else "--session=full"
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
                    assert query.startswith("asm func:"), (query, line)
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
                               ["explain entry", "explain detail=full entry", "asm func:entry"])
    assert (brief, full, raw) == ([[0], [3]], [[], [0, 3], []], [])
    expr = image("8bc1 03c2 83c007 6bc00b c3")
    pcs = [0, 2, 4, 7, 10]
    note = root / "notes.dfa"
    note.write_text("1004 ; arithmetic\n", encoding="utf-8")
    for extra in ((), (f"--project={note}",)):
        first, middle, last, compact, full = inspect(
            expr, ["explain detail=full entry 1", "next", "next", "explain entry", "explain detail=full entry"],
            compact=True, extra=extra)
        assert first+middle+last == full == [[], pcs, []] and compact == [pcs]
    # The same independent register chain before or inside a division
    # must not enter the return's source map. Keep the actual RET.
    dead = "41b908000000 0f1f4000 458d4901"
    for body in ("b825499224 f7e1 2bca d1e9 8d040a c1e802 c3",
                 "48b89324499224499224 48f7e1 4829d1 48d1e9 488d040a 48c1e802 c3"):
        ops = body.split()
        for pos in (0, 1, 2, len(ops)-1):
            pcs, ip = [], 0
            for i, op in enumerate(ops):
                if i == pos:
                    ip += len(bytes.fromhex(dead))
                pcs.append(ip)
                ip += len(bytes.fromhex(op))
            data = image(" ".join(ops[:pos]+[dead]+ops[pos:]))
            brief, full = inspect(data, ["explain entry", "explain detail=full entry"], compact=pos % 2 == 0)
            assert brief == [pcs] and full == [[], pcs, []], (pos, brief, full)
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
    brief, full, site, tail = inspect(data, ["explain entry", "explain detail=full entry",
                                            "explain call:100e 1", "next"], compact=True)
    assert brief == site+tail == [[4, 9, 14, 19, 21, 23], [32]]
    assert full == [[0], [4, 9, 14], [19, 21, 23], [28], [32]]
    delayed = with_call("4883ec28 39d1 4189c8 7305 e8c0000000 4883c428 c3")
    # MOV lies between CMP and Jcc, but does not produce the flags.
    assert inspect(delayed, ["explain entry"]) == [[[6], [4, 9, 11], [20]]]

    # A distant temporary assignment and its store share one line.
    # Neither the intervening copy nor the following overwrite belongs to it.
    stores = image("4885c9 740c b82a000000 4589d8 8902 31c0 c3")
    shifts = image("4885c9 740a 83f901 19c0 c1e81f 8902 c3")
    for data, expected in ((stores, [[0, 3], [10], [5, 13], [15], [], [17]]),
                           (shifts, [[0, 3], [5, 8, 10], [13], [], [15]])):
        pages = inspect(data, ["explain entry 2", "next", "next", "explain entry"], compact=True)
        assert pages[0]+pages[1]+pages[2] == pages[3] == expected, pages

    # Paired updates and stack operations can cover several instructions
    # even if their textual shorthand has just one navigable anchor.
    for code, expected in (
        ("89c8 c1e81f 01c8 d1f8 01c8 8902 c3", [0, 2, 5, 7, 9]),
        ("4889c8 48c1e83f 4801c8 48d1f8 488902 c3", [0, 3, 7, 10]),
        ("55 4889e5 4883ec40 31c0 48894d10 8b4510 01d0 4883c440 5d c3", [0, 1, 4]),
    ):
        assert inspect(image(code), ["explain entry 1"]) == [[expected]], code
    saves = image("55 4889e5 4157 4989cf 4156 4989d6 4155 4d89c5 4154 4d89cc 53 4883ec20 "
                  "8b4104 85c0 740a 03420c 83c008 83f02a 90 83c001 83e07f 83c820 2b4210 "
                  "4883c420 5b 415c 415d 415e 415f 5d c3")
    brief, = inspect(saves, ["explain entry 6"])
    assert brief == [[0, 1], [4, 9, 14, 19, 24], [6], [11], [16], [21]], brief

    # CDQ/CQO and IDIV form one expression. Both instruction PCs
    # belong to the returned quotient or remainder.
    for code, pcs in (
        ("89c8 41b80d000000 99 41f7f8 c3", [0, 2, 8, 9, 12]),
        ("4889c8 41b80d000000 4899 49f7f8 c3", [0, 3, 9, 11, 14]),
        ("89c8 41b80d000000 99 41f7f8 89d0 c3", [0, 2, 8, 9, 12, 14]),
    ):
        brief, detailed, again = inspect(image(code), ["explain entry", "explain detail=full entry", "explain entry"])
        assert brief == again == [pcs] and detailed == [[], pcs, []], (code, brief, detailed)

    short = image("85c9 7406 85d2 7402 8901 c3")
    brief, full = inspect(short, ["explain entry", "explain detail=full entry"])
    assert brief == full == [[0, 2, 4, 6, 8], [10]]
    repeated = image("85c9 7409 8911 4539c8 740a eb0d 895108 4539c8 7505 894104 eb03 895108 c3")
    brief, full = inspect(repeated, ["explain entry", "explain detail=full entry"])
    assert [6, 9, 16, 19] in brief and [6, 9] in full and [16, 19] in full
    loop = image("31c0 85d2 7407 03c1 83ea01 73f9 c3")
    assert inspect(loop, ["explain entry"]) == [[[0], [2, 4], [], [6], [8, 11], [], [13]]]

    # Materialized reads, a shared early exit and a later predicate.
    leaf = image("4885c9 7408 8b4104 85c0 7401 c3 31c0 c3")
    brief, full = inspect(leaf, ["explain entry", "explain detail=full entry"])
    assert brief == full == [[0, 3, 13, 15], [5], [8, 10, 12, 13, 15]]
    # Both arms set EAX to 1. One result is a single folded return,
    # the other adds 3 after the join in the scalar graph.
    arms = bytes.fromhex("55 4889e5 48894d10 48837d1000 7507 b801000000 eb05 b801000000")
    data, (entry, a, b) = program([b"\xc3", arms+b"\x5d\xc3", arms+bytes.fromhex("83c003 5dc3")])
    first, second = inspect(data, [f"explain {a:x}", f"explain detail=full {b:x}"])
    assert first == [[a-entry+n for n in (4, 8, 13, 15, 22, 28)]], first
    assert second == [[b-entry+n for n in (8, 13, 15, 22, 27, 31)]], second

    # Two decoded-window boundaries in one function. A skipped window
    # contributes no addresses to the next visible page.
    data, _ = program([bytes.fromhex("8901")*8221+b"\xc3"])
    pages = inspect(data, ["explain detail=full entry 5 4094", "next", "explain detail=full entry 5 8190",
                           "explain entry 3 4095"])
    for page, start, count in zip(pages, [4094, 4099, 8190, 4095], [5, 5, 5, 3]):
        assert page == [[2*i] for i in range(start, start+count)], page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
