"""Local substitution requires a complete overwrite and a single physical input."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_transfer_paths import program
from test_native_call_inputs import pe_call


def check(exe, root):
    path = root / "expressions.exe"

    def run(tail, *, use="01 c2", prefix=""):
        path.write_bytes(program(bytes.fromhex(prefix + " 89 c8 " + use + " " + tail + " 89 11 c3")))
        result = json.loads(subprocess.check_output(
            [exe, path, "--explain=entry", "--detail=full", "--source-map=full", "--native-limit=100", "--json"]))
        return [(line.strip(), list(map(lambda x: int(x, 16), source)))
                for block in result["lines"]
                for line, source in zip(block["text"].splitlines(), block["src"], strict=True)]

    # A compact layout may merge a label with its action. The ordered
    # view must use its own boundaries, including when sources are on.
    path.write_bytes(program(bytes.fromhex("85 c9 74 03 ff e2 90 c3")))
    for src in ("off", "full", "delta"):
        commands = b"explain detail=full entry 12\nexplain entry 12\nexplain detail=full entry 12\n"
        answers = subprocess.check_output([exe, path, "--session", "--json", "--source-map=" + src], input=commands)
        before, compact, after = map(json.loads, answers.splitlines())
        assert before["lines"] == after["lines"] and before["coverage"] == after["coverage"], (before, after)
        assert "L1007:" in before["lines"][-1]["text"] and compact["lines"]

    setup = "4c 8d 44 24 20 48 8d 54 24 28 48 c7 44 24 20 00000000"
    leaf = bytes.fromhex("48 8b 01 48 03 02 49 03 00 c3")
    pe_call(exe, path, [leaf], setup, slots=(0x1000, 0x1010), frame=0x48, after="31 d2 45 31 c0")
    call = 0x1014 + len(bytes.fromhex(setup))
    reply = json.loads(subprocess.check_output([exe, path, "--session", "--json"],
        input=f"explain call:{call:#x} 1\n".encode()))
    text = reply["lines"][0]["text"]
    assert "mem64[rsp+$20]=0" in text and "rsp+$28,rsp+$20" in text, reply

    for op, expected in (("31 c2", "edx^=ecx;"), ("01 c2", "edx+=ecx;")):
        rows = run("b8 01 00 00 00 31 ff", use=op)
        assert (expected, [0x1000, 0x1002]) in rows, rows
    assert ("eax=esi;", [0x1000, 0x1002]) in run("89 c2", use="89 f0")
    for tail in (
        "88 c3 31 c0",                    # AL read
        "b0 01 89 c3",                    # partial definition
        "89 31 31 c0",                    # observable store
        "8b 06 31 c0",                    # possibly faulting read
        "f0 01 11 31 c0",                 # atomic update
        "e8 77 00 00 00 31 c0",           # unknown call
        "85 f6 74 02 31 c0",              # one-sided replacement
        "0f 45 c1 89 c3",                 # conditional definition
        "89 f7 " * 16 + "31 c0",           # budget + 1
    ):
        rows = run(tail)
        assert any(s == [0x1000] and "eax=ecx" in t for t, s in rows), (tail, rows)
    assert ("edx+=ecx;", [0x1000, 0x1002]) in run("89 f7 " * 15 + "31 c0")
    rows = run("b8 01 00 00 00 72 02 31 ff", use="01 c2")
    assert not any("edx+=ecx" in t for t, s in rows), rows
    rows = run("31 c0", prefix="85 f6 74 02")
    assert not any("edx+=ecx" in t for t, s in rows), rows


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
