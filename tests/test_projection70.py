"""Selected argument evidence and indivisible lock operations in the ordered view."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_object_transfers import Orders


def check(exe, root):
    image = Orders()
    target = image.add("48 8b 01 48 03 02 c3")
    calls = []
    for suffix in ("", "48 8d 54 24 40", "b2 01", "85 c0 74 03 48 89 fa"):
        entry, (site,) = image.caller("48 89 cb 48 8d 54 24 38 "+suffix+" 83 c6 01 48 89 d9",
                                     target, wide=True)
        calls.append((entry+7, site))
    operations = [image.add(op+" c3") for op in (
        "f0 0f c1 41 04", "f0 48 0f c1 11", "f0 ff 01", "f0 83 29 01",
        "f0 0f c1 01 0f 92 c1", "f0 66 0f c1 01", "f0 67 0f c1 01",
        "f2 f0 0f c1 01", "f0 0f b1 01", "0f c1 01")]
    path = root / "inputs.dll"
    image.write(path)

    def query(*args):
        raw = subprocess.check_output([exe, path, "--source-map=full", "--json", *args])
        return json.loads(raw)["lines"]

    for index, (setter, call) in enumerate(calls):
        row, = query("--explain=call:"+hex(call), "--native-limit=1")
        assert (hex(setter) in row["src"][0]) == (index == 0), row
        assert ("rsp+$38" in row["text"]) == (index == 0), row
        if index == 1:
            assert hex(setter+5) in row["src"][0] and "rsp+$40" in row["text"], row
    expected = ["eax,flags=lock_xadd32([rcx+$4],eax);", "rdx,flags=lock_xadd64([rcx],rdx);",
                "flags=lock_inc32([rcx],CF);", "flags=lock_sub32([rcx],1);"]
    for index, at in enumerate(operations):
        row = query("--explain="+hex(at), "--detail=full")[0]
        assert row["src"][0] == [hex(at)], row
        if index < 4:
            assert row["text"].splitlines()[0] == expected[index], row
        elif index == 4:
            assert "flags=lock_xadd32" in row["text"] and "setb" in row["text"], row
        else:
            assert "lock_" not in row["text"] and "asm {" in row["text"], row
    raw = subprocess.check_output([exe, path, "--asm=func:"+hex(operations[0])])
    assert b"lock xadd" in raw, raw


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
