"""Aliased selector, overwritten slots and different mutable masks stay open."""
from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile
from test_native_object_transfers import Orders


def code(change=""):
    blob = bytearray()
    labels = {}
    patches = []

    def raw(s):
        blob.extend(bytes.fromhex(s))

    def rip(s, name):
        raw(s)
        patches.append((len(blob), name))
        raw("00 00 00 00")

    raw("48 83 ec 28")
    rip("8b 0d", "mask")
    rip("4c 8d 15", "head")
    for tag, slot in (("first", "10"), ("second", "14")):
        rip("48 8d 15", tag)
        raw("44 29 d2")
        raw("01 ca" if change == "sum" else "31 ca")
        raw("89 54 24 "+("10" if change == "repeat" else slot))
        if tag == "first" and change == "partial":
            raw("88 54 24 11")
    if change == "base":
        raw("41 ff c2")
    if change == "escape":
        raw("89 06")
    if change == "stack":
        raw("48 83 ec 08")
    labels["head"] = len(blob)
    raw("3c 02" if change == "bound" else "3c 01")
    rip("0f 87", "end")
    raw("0f b6 f9" if change == "selector" else "0f b6 f8")
    raw("8b 7c bc 10")
    rip("33 3d", "other" if change == "mask" else "mask")
    raw("48 63 ff 4c 01 d7")
    labels["jump"] = len(blob)
    raw("ff e7")
    labels["first"] = len(blob)
    raw("b8 17 00 00 00 eb 05")
    labels["second"] = len(blob)
    raw("b8 25 00 00 00")
    labels["end"] = len(blob)
    raw("48 83 c4 28 c3")
    labels["mask"] = len(blob)
    raw("42 00 00 00")
    labels["other"] = len(blob)
    raw("42 00 00 00")
    for offset, name in patches:
        struct.pack_into("<i", blob, offset, labels[name]-offset-4)
    return bytes(blob), labels


def check(exe, root):
    pe = Orders()
    targets = {}
    for change in ("", "bound", "selector", "mask", "sum", "repeat", "base", "partial", "stack", "escape"):
        raw, labels = code(change)
        targets[change] = pe.add(raw), labels
    path = root / "selectors.dll"
    pe.write(path)
    start, labels = targets[""]
    dispatch = start+labels["jump"]

    def run(*args):
        return json.loads(subprocess.check_output([exe, path, "--json", *args]))

    def condition(result):
        assert result["coverage"]["unresolved"], result
        assert result["lines"] and all("unchanged slots/frame/base/mask" in line["text"]
                                       for line in result["lines"]), result
        return result["lines"]

    body = f"--explain={start:#x}"
    result = run(body, "--native-limit=4096", "--detail=full", "--source-map=full")
    rows = condition(result)
    assert "XOR rel32" in str(rows) and all(len(r["src"]) == len(r["text"].splitlines()) for r in rows)
    slots = condition(run(f"--explain={dispatch:#x}[*]"))
    assert [int(row["at"], 16) for row in slots] == [start+labels[k] for k in ("first", "second")]
    assert condition(run(f"--explain={dispatch:#x}[*]", "--native-skip=1")) == slots[1:]
    condition(run(f"--explain={dispatch:#x}[1]"))
    condition(run(body, "--detail=full", "--native-limit=1", "--native-skip=16"))
    condition(run(f"--asm=func:{start:#x}", "--native-skip=16", "--native-limit=1"))
    condition(run(f"--explain=slice:back:{start:#x},return", "--native-limit=1"))
    # Labels have a real address reference in each LEA. The possible
    # selector must not add a proven control reference at the jump.
    for slot in slots:
        assert all(line["at"] != hex(dispatch) for line in run("--xref="+slot["at"])["lines"])
    directory = run("--list=switches")
    assert len(directory["lines"]) == 1 and "possible XOR" in str(directory), directory
    for change, (pc, _) in targets.items():
        summary = run(f"--list=summary:{pc:#x}")
        assert f"switches={int(not change)}" in str(summary["lines"]), (change, summary)
        assert summary["coverage"]["unresolved"], (change, summary)
    query = f"explain detail=full {start:#x} 100\n"
    for other in (f"calls {start:#x}", f"explain {dispatch:#x}[1]", "list switches"):
        data = subprocess.check_output([exe, path, "--session", "--json"],
                                       input=(query+other+"\n"+query).encode())
        before, _, after = map(json.loads, data.splitlines())
        assert condition(before) == condition(after)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
