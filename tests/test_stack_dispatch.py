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
    frame = change.startswith("bp")
    literal = change.startswith("literal")
    if frame:
        raw("48 89 c5" if change == "bp_unknown" else "48 8d 6c 24 28")
    if not literal:
        rip("8b 0d", "mask")
    rip("4c 8d 15", "head")
    for tag, slot in (("first", "10"), ("second", "14")):
        rip("48 8d 15", tag)
        raw("44 29 d2")
        if literal:
            raw("83 f2 42")
        else:
            raw("01 ca" if change == "sum" else "31 ca")
        if frame and change != "bp_alias":
            raw("89 55 "+("e8" if tag == "first" else "ec"))
        else:
            raw("89 54 24 "+("10" if change == "repeat" else slot))
        if tag == "first" and change == "partial":
            raw("88 54 24 11")
    if change == "base":
        raw("41 ff c2")
    if change == "escape":
        raw("89 06")
    if change == "stack":
        raw("48 83 ec 08")
    if change == "bp_write":
        raw("48 89 cd")
    if change == "bp_overlap":
        raw("88 54 24 12")
    labels["head"] = len(blob)
    raw({"bound": "3c 02", "word": "66 83 f8 01", "dword": "83 f8 01", "qword": "48 83 f8 01",
         "high_half": "83 f8 01", "exclusive": "3c 02"}.get(change, "3c 01"))
    if change == "flags":
        raw("85 d2")
    if change == "schedule":
        raw("0f b6 f8 45 89 c1")
    rip("0f 83" if change == "exclusive" else "0f 87", "end")
    if change == "schedule":
        raw("41 ff c0 45 89 c1")
    if change == "select_write":
        raw("b0 01")
    if change == "key_first":
        rip("44 8b 05", "mask")
    if change not in ("schedule", "qword", "high_half"):
        raw({"selector": "0f b6 f9", "word": "0f b7 f8", "dword": "89 c7"}.get(change, "0f b6 f8"))
    if change == "partial_index":
        raw("66 89 cf")
    if change.startswith("window"):
        raw("90 " * int(change[6:]))
    if frame:
        raw("8b 7c bd e8")
    elif change in ("qword", "high_half"):
        raw("8b 7c 84 10")
    elif change == "renamed":
        raw("44 8b 44 bc 10 45 89 c1")
    else:
        raw("8b 7c 7c 10" if change == "scale" else "8b 7c bc 10")
    if change == "alias":
        raw("89 02")
    if change == "called":
        rip("e8", "end")
    if literal:
        raw("83 f7 43" if change == "literal_wrong" else "83 f7 42")
    elif change == "key_first":
        raw("44 31 c7")
    elif change == "renamed":
        rip("44 33 0d", "mask")
    else:
        rip("33 3d", "other" if change == "mask" else "mask")
    if change == "origin_write":
        raw("41 89 da")
    if change == "renamed":
        raw("49 63 d1 49 8d 34 12 48 89 f7")
    else:
        raw("48 63 ff 4c 01 d7")
    if change == "late_write":
        raw("40 88 c7")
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



def perturb(exe, root):
    positives = ("word", "dword", "qword", "schedule", "exclusive", "key_first", "renamed",
                 "literal", "bp", "bp_alias", "window24")
    negatives = ("high_half", "partial_index", "flags", "select_write", "alias", "called",
                 "origin_write", "scale", "late_write", "literal_wrong", "bp_unknown",
                 "bp_write", "bp_overlap", "window25")
    pe = Orders()
    cases = {}
    for change in positives+negatives:
        blob, labels = code(change)
        cases[change] = (pe.add(blob), labels)
    path = root/"perturbed.dll"
    pe.write(path)
    for change, (start, labels) in cases.items():
        dispatch = start+labels["jump"]
        summary = json.loads(subprocess.check_output(
            [exe, path, "--json", f"--list=summary:{start:#x}"]))
        assert f"switches={int(change in positives)}" in str(summary["lines"]), (change, summary)
        assert summary["coverage"]["unresolved"], (change, summary)
        if change in positives:
            page = json.loads(subprocess.check_output(
                [exe, path, "--json", f"--explain={dispatch:#x}[*]", "--native-skip=1", "--native-limit=1"]))
            assert page["coverage"]["unresolved"] and len(page["lines"]) == 1, (change, page)
            line = page["lines"][0]
            assert int(line["at"], 16) == start+labels["second"], (change, page)
            assert "unchanged slots/frame/base/mask" in line["text"], (change, page)
    print(len(positives), "perturbations and", len(negatives), "counterexamples verified")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
        perturb(Path(sys.argv[1]).resolve(), Path(folder))
