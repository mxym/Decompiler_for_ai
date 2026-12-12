"""Static control flow, page anchors and project notes on short alternatives."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_query import program


def check(exe, root):
    branch = "85 c9 74 08 c7 02 01000000 eb 06 c7 02 02000000 c3"
    data, (entry, side, shared, early, chain) = program(list(map(bytes.fromhex, (
        branch,
        "45 85 c0 74 04 " + branch,  # another entry into the first arm
        "45 85 c0 74 12 " + branch,  # another edge to the join
        "85 c9 74 07 c7 02 01000000 c3 c7 02 02000000 c3",
        "85 d2 74 0c " + branch,
    ))))
    path, project = root / "status.dll", root / "status.dfa"
    path.write_bytes(data)
    project.write_text("100a ; jump\n100c ; alternate\n1012 ; end\n", encoding="utf-8")
    commands = []
    for mode in ("explain", "decompile"):
        commands += [f"{mode} {entry:x} 20", f"{mode} {entry:x} 2", "next", "next",
                     f"{mode} {entry:x} 1 2", "asm @1 1", f"{mode} {entry:x} 1 3"]
    commands += [f"explain {x:x} 20" for x in (side, shared, early, chain)]
    out = subprocess.check_output([exe, path, "--session-compact", "--project=" + str(project)],
                                  env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=30,
                                  input=("\n".join(commands) + "\n").encode())
    rows = [json.loads(line)["lines"][0] for line in out.splitlines()]
    assert len(rows) == len(commands), rows
    for i in (0, 7):
        full, first, middle, last, marker, asm, other = rows[i:i+7]
        text = full["text"]
        assert text == "\n".join(x["text"] for x in (first, middle, last)), text
        assert all(text.count("// " + note) == 1 for note in ("jump", "alternate", "end")), text
        assert marker["text"] == "} else { // jump" and "goto" not in text, text
        assert marker["rva"] == middle["rva"] == asm["rva"] == entry + 10
        assert asm["text"].startswith("jmp ") and "1012" in asm["text"], asm
        assert other["rva"] == entry + 12 and last["rva"] == entry + 18
    outside, joined, returned, both = [row["text"] for row in rows[-4:]]
    assert "{" not in outside and f"goto L{side+9:x}" in outside, outside
    assert "else" not in joined and f"goto L{shared+23:x}" in joined and f"L{shared+23:x}:" in joined, joined
    assert "\n ret\n}\nmem32[rdx]=2" in returned, returned
    assert "if (edx && ecx) {" in both and "} else {" in both, both

    # A final INT3 has no local fall-through within this recorded extent.
    # It still carries an explicit interruption warning. An earlier INT3 or
    # a separate unresolved exit must keep the original branch and label.
    # Keep the original TEST as well if INT3 can observe its flags.
    guard="85 c9 74 02 89 02 "
    image, targets=program([bytes.fromhex(guard+ending) for ending in
                            ("01 d0 cc", "01 d0 cc c3", "39 d0 74 01 cc ff e0", "01 d0 cd 2e c3", "cc")])
    path.write_bytes(image)
    commands=[f"decompile {ip:x} 20" for ip in targets]
    result=subprocess.check_output([exe,path,"--session"],timeout=30,
                                   input=("\n".join(commands)+"\n").encode())
    answers=[json.loads(line) for line in result.splitlines()]
    assert all("partial: interrupt transfer" in a["scope"] for a in answers),answers
    code=["\n".join(row["text"] for row in a["lines"]) for a in answers]
    assert "if (ecx != 0) mem32[rdx] = eax;" in code[0] and "int3" in code[0],code
    assert all("goto " in part for part in code[1:]),code
    assert "test32(" in code[-1],code[-1]


def check_regions(exe, root):
    first = "89 02 45 85 c0 74 03 89 42 04 "
    tail = "89 42 08 "
    nested = "85 c9 74 0d " + first + tail
    shared = "85 c9 74 0a " + first
    loop = first + tail + "ff c9 85 c9 75 ed "
    arms = "85 c9 74 0f " + first + tail + "eb 03 89 42 0c "
    data, sites = program(list(map(bytes.fromhex, (
        nested + "c3", shared + "c3", loop + "c3", arms + "c3",
        "85 c0 74 07 " + loop + "c3",    # second entrance into the loop
        "85 c0 74 0b " + nested + "c3",  # reaches a guarded store directly
        nested + "ff e0",                # unknown continuation
    ))))
    path = root / "records.dll"
    path.write_bytes(data)
    commands = [f"{mode} {ip:x} 40" for mode in ("explain", "decompile") for ip in sites]
    # Every page start must keep the original evidence address, including
    # braces that share their address with the actual continuation.
    offsets = [0, 4, 6, 14, 17, 19, 22, 22]
    for mode in ("explain", "decompile"):
        commands += [f"{mode} {sites[3]:x} 1"] + ["next"] * (len(offsets)-1)
        for i in range(len(offsets)):
            commands += [f"{mode} {sites[3]:x} 1 {i}", "asm @1 1"]
    out = subprocess.check_output([exe, path, "--session-compact"], timeout=30,
                                  input=("\n".join(commands)+"\n").encode())
    answers = [json.loads(line) for line in out.splitlines()]
    assert len(answers) == len(commands) and all("error" not in x for x in answers), answers
    rows = [answer["lines"][0] for answer in answers]
    text = [r["text"] for r in rows]
    assert text[0] == "if (ecx) {\n [rdx]=eax\n if (r8d) [rdx+4]=eax\n [rdx+8]=eax\n}\nret", text[0]
    assert text[1] == text[0].replace(" [rdx+8]=eax\n", ""), text[1]
    assert text[2].startswith("do {\n") and "\n ecx--\n} while (ecx)\nret" in text[2], text[2]
    assert text[3] == text[0].replace("}\nret", "} else {\n [rdx+12]=eax\n}\nret"), text[3]
    assert "\n  if (r8d != 0) mem32[rdx+4] = eax;" in text[len(sites)], text[len(sites)]
    for mode in range(2):
        base = mode * len(sites)
        assert all("goto" not in line for line in text[base:base+4]), text[base:base+4]
        outside, crossing, unknown = text[base+4:base+7]
        assert "while" not in outside and f"goto L{sites[4]+11:x}" in outside, outside
        assert f"goto L{sites[5]+18:x}" in crossing and f"L{sites[5]+18:x}:" in crossing, crossing
        store = "mem32[rdx+4] = eax;" if mode else "[rdx+4]=eax"
        assert "\n}\n" + store + "\n" in crossing, crossing
        assert "partial" in answers[base+6]["scope"] and f"L{sites[6]+17:x}:" in unknown, unknown
        start = 2*len(sites) + 3*mode*len(offsets)
        pages = rows[start:start+len(offsets)]
        assert "\n".join(r["text"] for r in pages) == text[base+3], pages
        for i, offset in enumerate(offsets):
            j = start + len(offsets) + 2*i
            assert rows[j] == pages[i] and rows[j+1]["rva"] == pages[i]["rva"] == sites[3]+offset, rows[j:j+2]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
        check_regions(Path(sys.argv[1]).resolve(), Path(folder))
    print("[PASS] nested branches, loops, paging and alternate entries")
