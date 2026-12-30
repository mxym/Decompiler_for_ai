"""Equality ladders built from translations, not indexed transfers."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf_split import framed
from test_native_export_loop import exported


def build(negative="", reverse=False):
    data = bytearray()
    fixups, sites, labels = [], [], {}

    def emit(s):
        sites.append(0x1000+len(data))
        data.extend(bytes.fromhex(s))

    def jump(op, label):
        emit(op+" 00")
        fixups.append((len(data)-1, label))

    if negative == "entry":
        emit("45 85 c0")
        jump("74", "c")
        sites.clear()
    emit("85 d2")
    jump("74", "end")
    emit("8d 42 fe")
    emit("85 c0")
    jump("74", "a")
    emit("83 e8 05" if negative != "word" else "66 83 e8 05")
    jump("74", "b")
    emit("ff c0")
    jump("74", "a")
    emit("83 c0 09")
    jump("74", "c")
    emit("83 e8 12" if negative != "duplicate" else "83 e8 05")
    jump("74", "d")
    emit("83 f8 0b")
    jump("75" if reverse else "74", "other" if reverse else "e")
    items = [
        ("other", "83 c1 22"),
        ("e", "f7 d1"),
        ("c", "83 c1 ff" if negative != "store" else "89 08"),
        ("d", "69 c9 23 01 00 00"),
        ("b", "c1 c1 03"),
        ("a", "83 f1 05"),
    ]
    if reverse:
        items[0], items[1] = items[1], items[0]
    for i, (name, ins) in enumerate(items):
        labels[name] = len(data)
        emit(ins)
        if i+1 < len(items):
            jump("eb", "a" if negative == "second" and name == "c" else "end")
    labels["end"] = len(data)
    evidence = sites.copy()
    if negative == "flags":
        emit("11 d1")
    if negative == "counter":
        emit("01 c1")
    # Force each branch to rejoin a shared arithmetic continuation.
    for ins in ("8d 04 09", "31 d0", "44 01 c0", "c3"):
        emit(ins)
    for offset, name in fixups:
        struct.pack_into("b", data, offset, labels[name]-offset-1)
    return data, evidence


def run(exe, top):
    img = top / "input"

    def query(raw, *cmd, mapped=True):
        img.write_bytes(raw)
        argv = [exe, img, "--json=v1", "--session", "--gpu=off"]
        if mapped:
            argv.append("--source-map")
        answers = subprocess.check_output(
            argv, input=("\n".join(cmd)+"\n").encode(), timeout=20,
            env=dict(os.environ, DFA_CACHE=str(top / "cache")))
        result = list(map(json.loads, answers.splitlines()))
        assert len(result) == len(cmd)
        return result

    def lines(item):
        return [s.strip() for line in item["lines"] for s in line["text"].splitlines()]

    def pack(code):
        return (exported(code), framed([(0x1000, code, "")]))

    explain, full = "explain 0x1000 128", "explain detail=full 0x1000 128"
    expected = ("switch (edx) {0:pass, [2,6]:ecx^=5, 7:ecx=rol32(ecx,3), "
                "-3:ecx-=1, 15:ecx*=0x123, 26:ecx=~ecx, default:ecx+=34}")
    for reverse in (False, True):
        code, truth = build(reverse=reverse)
        for data in pack(code):
            a, b, asm, c, short = query(data, explain, full, "asm func:0x1000 128", explain, "explain 0x1000 1")
            assert a == c and expected in lines(a) and lines(short) == [expected], (reverse, a, short)
            assert a["lines"][0]["src"][0] == truth and not a.get("src_truncated"), a
            assert "switch (" not in str(b) and "switch (" not in str(asm)
            prior, view = query(data, full, explain, mapped=False)
            assert lines(view) == lines(a) and lines(prior) == lines(b)
    for problem in ("entry", "counter", "duplicate", "word", "store", "second", "flags"):
        for data in pack(build(problem)[0]):
            view, = query(data, explain)
            assert lines(view) and "switch (" not in str(view), (problem, view)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as wd:
        run(sys.argv[1], Path(wd))
