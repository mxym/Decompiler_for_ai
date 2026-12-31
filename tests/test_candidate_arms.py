"""Candidate rows are evidence, never unconditional edges or ABI inputs."""
from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile

from test_native_transfer_paths import program


def check(exe, root):
    path = root / "slots.exe"

    def page(*opts):
        cmd = [exe, path, "--json", *opts]
        return json.loads(subprocess.check_output(cmd, timeout=10))

    data = program(bytes.fromhex("48 8d 15 39 10 00 00 48 63 04 8a 48 01 d0 ff e0"))
    data[0x220:0x226] = bytes.fromhex("b8 01000000 c3")
    data[0x230:0x236] = bytes.fromhex("b8 02000000 c3")
    for dest, count in ((0x1030, 2), (0x1020, 1), (0, 1)):
        struct.pack_into("<iiii", data, 0x440, -0x1020, dest - 0x2040, -0x1020, 0)
        path.write_bytes(data)
        opts = ["--explain=entry", "--detail=full"]
        full = page(*opts, "--native-limit=100")
        assert full["coverage"]["status"] == "partial", full
        arms = [x for x in full["lines"] if x["text"].startswith("if slot ")]
        assert len(arms) == count and all("unproven" in x["text"] for x in arms), full
        assert all(("eax" in x["text"] or "return" in x["text"]) for x in arms), full
        if dest == 0x1030:
            assert "[0,2]" in arms[0]["text"], arms
        assert not page("--xref=0x1030")["lines"]
        assert not page("--calls=entry")["lines"]
        skip = 0
        shown = []
        for _ in range(20):
            part = page(*opts, "--native-limit=1", "--native-skip=" + str(skip))
            shown.extend(x for x in part["lines"] if x["text"].startswith("if slot "))
            if not part.get("limited"):
                break
            skip = part["next"]["skip"]
        assert shown == arms, shown
    # The sixth row can expose a flag consumer or another access.
    # A seventh row must use the exact indexed continuation.
    struct.pack_into("<iiii", data, 0x440, -0x1020, -0x1020, -0x1020, 0)
    for stores in (5, 6):
        code = bytes.fromhex("89 01 "*stores+"c3")
        data[0x220:0x220+len(code)] = code
        path.write_bytes(data)
        arm = page(*opts, "--native-limit=100", "--source-map=full")["lines"][-1]
        assert arm["src"] == [[hex(0x1020+2*i) for i in range(6)]]
        assert arm["text"].count("[rcx]=eax") == stores
        assert ("... see 0x100e[0]" in arm["text"]) == (stores == 6)
    # A branch back into the primary stream cannot start a new arm.
    struct.pack_into("<iiii", data, 0x440, -0x1040, -0x1040, -0x1040, 0)
    path.write_bytes(data)
    assert all("if slot " not in x["text"] for x in page(*opts)["lines"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(sys.argv[1], Path(temp))
