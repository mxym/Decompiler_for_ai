"""Evidence thresholds, direct data references and local cold overlap."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from test_native_query import image, program
from test_sys_cycles import cold_dispatch, emit


def check(exe, root):
    path = root / "shape.dll"

    def run(arg):
        raw = subprocess.check_output([exe, path, "--json", arg, "--native-limit=128"])
        return json.loads(raw)

    def summary(addr="entry"):
        return run("--list=summary:"+addr)["lines"][0]["text"]

    def tags(count):
        body = bytearray()
        for i in range(count):
            body.extend(b"\x3d"+struct.pack("<I", 0x12480402+i))
            body.extend(bytes([0x74, 7*(count-i-1)]))
        return body + b"\x75" + struct.pack("b", -len(body)-2) + b"\xc3"

    block = bytes.fromhex("21 d0 09 f8 31 d0 f7 d0 0f af c1")
    data, entries = program([block*4+b"\xc3", block*3+b"\xc3", tags(4), tags(3)])
    path.write_bytes(data)
    a, b, c, d = (summary(hex(x)) for x in entries)
    assert "MBA-like" in a and "MBA-like" not in b, (a, b)
    assert "CFF?" in c and "CFF?" not in d, (c, d)
    assert "VM-like" not in str([a, b, c, d])

    for variant in ("yes", "unreferenced", "mutable", "changed"):
        data = image()
        data[0x400:0x410] = bytes.fromhex("63 7c 77 7b f2 6b 6f c5 30 01 67 2b fe d7 ab 76")
        emit(data, 0, "48 8d 05 f9 0f 00 00 c3")
        if variant == "unreferenced":
            data[0x203] -= 1
        elif variant == "mutable":
            data[0x98+240+40+39] |= 0x80
        elif variant == "changed":
            data[0x40f] ^= 1
        path.write_bytes(data)
        s = summary()
        assert ("AES S-box prefix xref +0x1000 -> +0x2000" in s) == (variant == "yes"), (variant, s)

    for change in ("unrelated", "target", "selector"):
        data, _, _ = cold_dispatch()
        # The taken PC is one byte inside a cold MOV. The default entry,
        # selector and slots stay independently checkable in the first case.
        emit(data, 0x75, "75 01 b8 90 90 90 90 c3")
        if change == "target":
            struct.pack_into("<i", data, 0x408, 0x1078-0x2000)
        if change == "selector":
            emit(data, 0x75, "75 d4 c3")
        path.write_bytes(data)
        kept = change == "unrelated"
        assert ("switches=1" in summary()) == kept
        assert bool(run("--list=switches")["lines"]) == kept
        answer = run("--explain=entry")
        assert ("switch (ecx" in str(answer["lines"])) == kept
        assert "overlapping" in str(answer["coverage"]["unresolved"]), answer


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
