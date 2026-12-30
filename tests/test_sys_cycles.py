"""Partial first traversals. Always keep the original external entry and latch evidence."""
from pathlib import Path
import json
import os
import struct
import subprocess
import sys
import tempfile

from test_native_query import program
from test_native_switch_closure import emit, fixture
from cli_views import session_row


def ring(count, write=False, out_of_line=False):
    code = bytearray.fromhex("31 c0")
    labels, refs = {}, []

    def emit(op, branch="", target=None):
        code.extend(bytes.fromhex(op))
        if branch:
            code.extend(bytes.fromhex(branch))
            refs.append((len(code),target))
            code.append(0)

    for i in range(1,count):
        emit(f"83 fa {i:02x}", "74", i)
    for i in range(count):
        labels[i] = len(code)
        emit(["8d 04 48", "83 f0 53", "83 c0 07"][i%3])
        if write and i == 1:
            emit("41 89 01")
        if i == count-1:
            labels["test"] = len(code)
            emit("ff c1 44 39 c1", "72", "extra" if out_of_line else 0)
        else:
            emit("ff c1 44 39 c1", "73", "end")
    labels["end"] = len(code)
    emit("c3")
    if out_of_line:
        labels["extra"] = len(code)
        emit("83 c0 09", "eb", 0)
    for off, name in refs:
        code[off] = (labels[name]-off-1) & 255
    return code,labels,refs


def exercise(exe, folder):
    cases = [ring(2), ring(3), ring(5), ring(3,out_of_line=True), ring(2,write=True)]
    path = folder / "cycles.dll"
    data, starts = program([b"\xc3"]+[bytes(code) for code,_,_ in cases])
    path.write_bytes(data)

    def request(queries):
        res = subprocess.check_output(
            [exe, path, "--json=v1", "--session", "--source-map"],
            input=("\n".join(queries)+"\n").encode(), timeout=25,
            env=dict(os.environ,DFA_CACHE=str(folder/"cache")))
        return list(map(json.loads, res.splitlines()))

    for (code, labels, refs), at in zip(cases, starts[1:], strict=True):
        commands = [session_row(mode, f"0x{at:x} 100") for mode in ("explain detail=full","explain","asm func:")]
        forward = request(commands)
        backward = request(list(reversed(commands)))[::-1]
        for a,b in zip(forward, backward, strict=True):
            assert not a["limited"] and a["lines"] == b["lines"], (a,b)
        for item in forward[:2]:
            line, = item["lines"]
            rows = line["text"].splitlines()
            assert len(rows)==len(line["src"]), line
            if b"\x41\x89\x01" in code:
                assert "while" not in line["text"] and "goto L" in line["text"], line
                continue
            assert line["text"].count("do {")==1 and line["text"].count("} while")==1, line
            head = next(i for i,s in enumerate(rows) if "do {" in s)
            latch = next(i for i,s in enumerate(rows) if "} while" in s)
            for i,offset in labels.items():
                if not isinstance(i,int) or not i:
                    continue
                dest = f"L{at+offset:x}"
                assert any(dest in s for s in rows[:head]) and any(
                    dest+":" in s for s in rows[head:latch]), (dest,line)
            assert at+refs[-1][0]-1 in line["src"][latch], (refs,line)
            assert sum(at+labels[1] in group for group in line["src"]) == 1, line
        assert sum(r["text"].count("ret") for r in forward[2]["lines"]) == 1, forward[2]


def cold_dispatch(change="", common=False):
    data = fixture()
    loop, labels, refs = ring(3)
    later = 0x1005+labels[1]
    emit(data, 0, "45 85 c9 75 3b")  # A separate branch selects the cold path.
    if change == "exit":
        off, _ = next(ref for ref in refs if ref[1] == "end")
        loop[off] = 0x1067-(0x1005+off+1)
    data[0x205:0x205+len(loop)] = loop
    emit(data, 0x40, "83 f9 02 77 30 4c 8d 05 b4 0f 00 00 89 c9 49 63 04 88 4c 01 c0 ff e0")
    for i, ip in enumerate(range(0x1060, 0x1076, 7), 1):
        dest = later if change == "enter" and i == 2 else 0x107c if common else 0x107f
        emit(data, ip-0x1000, f"b8 {i:02x} 00 00 00 eb {(dest-ip-7)&255:02x}")
    if common:
        emit(data, 0x7c, "83 f0 05 c3")
    targets = (0x1060, 0x1067, later if change == "slot" else 0x106e)
    struct.pack_into("<iii", data, 0x400, *(pc-0x2000 for pc in targets))
    return data, later, 0x1005+refs[-1][0]-1


def exercise_dispatch(exe, folder):
    path = folder / "cold-dispatch.dll"
    commands = ["switches * 50", "explain entry 100", "explain detail=full entry 100"]
    for change, common in (("", False), ("", True), ("slot", False), ("enter", False), ("exit", False)):
        data, later, latch = cold_dispatch(change, common)
        path.write_bytes(data)
        for schema in ("v1", "v2"):
            def read(order):
                raw = subprocess.check_output(
                    [exe, path, "--json="+schema, "--session", "--source-map"],
                    input=("\n".join(order)+"\n").encode(), timeout=25,
                    env=dict(os.environ,DFA_CACHE=str(folder/"cache")))
                return list(map(json.loads, raw.splitlines()))

            listing, brief, full = read(commands)
            first, again, _ = read(commands[::-1])
            assert [brief["lines"], full["lines"]] == [again["lines"], first["lines"]], (brief, full)
            assert "switch ecx[0..2]" in listing["lines"][0]["text"], (change, listing)
            for item in (brief, full):
                assert "partial" not in item.get("scope", "") and not item["limited"], (change, item)
                if schema == "v2":
                    assert item["coverage"]["unresolved"] == [], (change, item)
                rows = []
                for row in item["lines"]:
                    parts = row["text"].splitlines()
                    assert len(parts) == len(row["src"]), row
                    rows.extend(zip(parts,row["src"],strict=True))
                text = "\n".join(row for row,_ in rows)
                assert "switch (ecx at +0x1040)" in text, (change, item)
                if change:
                    assert "do {" not in text and f"goto L{later:x}" in text, (change, item)
                    continue
                assert text.count("do {")==1 and text.count("} while")==1, item
                head = next(i for i,(row,_) in enumerate(rows) if "do {" in row)
                tail = next(i for i,(row,_) in enumerate(rows) if "} while" in row)
                assert any(f"goto L{later:x}" in row for row,_ in rows[:head]), item
                assert any(f"L{later:x}:" in row for row,_ in rows[head:tail]), item
                assert (hex(latch) if schema=="v2" else latch) in rows[tail][1], item
                assert all("switch" not in row and "=>" not in row for row,_ in rows[head:tail]), item
            if not change:
                for item in (brief, full) if common else (full,):
                    assert "0:+0x1060 =>" in "\n".join(row["text"] for row in item["lines"]), item


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exe, root = Path(sys.argv[1]).resolve(), Path(folder)
        exercise(exe,root)
        exercise_dispatch(exe,root)
