"""Ordinary data/control dependence, register slices and explicit gaps."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from test_native_object_transfers import Orders


def check(exe, root):
    path = root / "slice.dll"
    pe = Orders()
    diamond = pe.add("85 c9 74 04 89 d0 eb 03 44 89 c0 83 c0 10 c3")
    sub = pe.add("89 d0 b4 12 c3")
    slot = pe.add("89 4c 24 08 8b 44 24 08 c3")
    call = pe.add("89 d1 ff d0 83 c0 02 c3")
    joined = pe.add("89 d0 85 c9 74 02 89 df 83 c0 10 c3")
    partial = pe.add("89 4c 24 08 88 54 24 09 8b 44 24 08 c3")
    clear = pe.add("89 d0 31 c0 c3")
    loop = pe.add("31 c0 01 d0 ff c9 75 fa c3")
    alias = pe.add("89 4c 24 08 89 17 8b 44 24 08 c3")
    undef = pe.add("0f af ca 74 02 89 d0 c3")
    killed = pe.add("0f af ca 85 d2 74 02 89 d0 c3")
    # Each branch can reach the shared constant independently.
    def many(n):
        return pe.add(" ".join(f"85 c9 74 {4*i+1:02x}" for i in reversed(range(n)))+" c3 b8 01 00 00 00 c3")
    eight, nine = many(8), many(9)
    external = pe.add("8b 41 04 c3")
    pe.write(path)
    project = root / "args.dfa"
    project.write_text(f"{diamond:x} u32 pick(u32 flag, u32 a, u32 b)\n")

    def run(*args, code=0, commands=None):
        p = subprocess.run([exe, path, "--json", "--source-map=full", *args], capture_output=True, input=commands)
        assert p.returncode == code, (args, p.returncode, p.stderr, p.stdout)
        if commands:
            return list(map(json.loads, p.stdout.splitlines()))
        return json.loads(p.stdout or p.stderr)

    def view(pc, value="return", direction="back", *args, **kw):
        return run(f"--explain=slice:{direction}:{pc:#x},{value}", *args, **kw)

    def rows(base, result):
        assert all(len(line["src"]) == len(line["src"][0]) == 1 for line in result["lines"])
        return {int(line["src"][0][0], 16) - base: line["text"] for line in result["lines"]}

    answer = view(diamond)
    back = rows(diamond, answer)
    assert list(back) == [0, 2, 4, 8, 11, 14], back
    verbose = view(diamond, "return", "back", "--detail=full")
    expanded = rows(diamond, verbose)
    assert "guard" in expanded[2] and "fall" in expanded[4] and "taken" in expanded[8]
    assert all("possible RAX" in t for t in expanded.values()) and not answer["coverage"]["unresolved"]
    assert "via" not in expanded[11] and "via" not in expanded[14]
    assert list(back) == list(expanded) and answer["coverage"] == verbose["coverage"]
    assert f"[@{diamond+2:x}:F]" in back[4] and f"[@{diamond+2:x}:T]" in back[8]
    assert all("[?ret=rax]" in t for t in back.values())
    assert "flags=test(" in back[0] and sum(map(len, back.values())) < sum(map(len, expanded.values()))
    assert "undefined flag" in str(view(undef, "arg1", "forward")["coverage"])
    assert "undefined flag" not in str(view(killed, "arg1", "forward")["coverage"])
    assert "guard display limit" not in str(view(eight)["coverage"])
    limited = view(nine, "return", "back", "--native-limit=100")
    assert "guard display limit" in str(limited["coverage"]), limited
    assert "more guards unresolved" in rows(nine, limited)[37]
    assert view(nine, "return", "back", "--native-limit=1")["coverage"] == limited["coverage"]
    assert list(rows(joined, view(joined))) == [0, 8, 11]
    assert list(rows(sub, view(sub+4, "al"))) == [0, 4]
    assert list(rows(sub, view(sub+4, "ah"))) == [2, 4]
    assert list(rows(sub, view(sub+4, "ax"))) == [0, 2, 4]
    assert list(rows(clear, view(clear))) == [2, 4]
    assert list(rows(clear, view(clear, "edx", "forward"))) == [0]
    assert list(rows(slot, view(slot+4, "mem32[rsp+0x8]"))) == [0, 4]
    assert list(rows(slot, view(slot, "arg1", "forward"))) == [0, 4, 8]
    for at, cause in ((partial, "partial or unknown"), (alias, "alias"), (call, "call"), (external, "memory")):
        result = view(at)
        assert cause in str(result["coverage"]["unresolved"]), result
        assert "boundary" in str(result["lines"]), result
    assert list(rows(call, view(call+2, "call", "forward"))) == [2, 4, 7]
    q = view(call+2, "call")
    assert q["coverage"]["unresolved"] and "?ABI:gpr" in str(q["lines"])
    assert "possible ABI" in str(view(call+2, "call", "back", "--detail=full")["lines"])
    assert {0, 2, 4, 6, 8} == set(rows(loop, view(loop)))
    taken = rows(diamond, view(diamond, "arg1", "forward"))
    assert {0, 2, 4, 8, 11, 14} == set(taken), taken
    assert "[@" in taken[8] and "[@" not in taken[11]
    named = view(diamond, "var:flag", "forward", "--project="+str(project))
    assert set(rows(diamond, named)) == set(taken) and "flag in rcx" in str(named["lines"])
    assert list(rows(diamond, view(diamond, "arg2", "forward"))) == [0, 2, 4, 11, 14]
    for n, line in enumerate(answer["lines"]):
        page = view(diamond, "return", "back", "--budget=tokens:1", f"--native-skip={n}")
        assert page["lines"] == [line] and page["coverage"] == answer["coverage"]
    query = f"explain slice:back:{diamond:#x},return 100\n"
    other = f"explain slice:forward:{diamond:#x},arg2 100\n"
    first, _, again = run("--session", commands=(query+other+query).encode())
    assert first["lines"] == again["lines"] == answer["lines"]
    view(diamond+1, "rcx", code=3)
    view(diamond, "call", code=3)
    view(diamond, "var:unknown", code=3)
    view(diamond, "arg0", code=3)
    run("--explain=slice:back:1010,rcx", code=2)
    run("--explain=slice:bad:0x1010,rax", code=3)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
