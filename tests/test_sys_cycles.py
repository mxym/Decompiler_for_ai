"""Partial first traversals. Always keep the original external entry and latch evidence."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

from test_native_query import program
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
            [exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exercise(Path(sys.argv[1]).resolve(),Path(folder))
