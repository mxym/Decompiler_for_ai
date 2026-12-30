"""A bounded context consumes ordinary call, layout and literal evidence."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

from test_native_object_transfers import Orders
from test_e1_display_discovery import win_catalog


def check(exe, root):
    path = root / "context.dll"
    cache = root / "cache"
    env = dict(os.environ, DFA_CACHE=str(cache))

    def run(*args, code=0, commands=None):
        p = subprocess.run([exe, path, *args, "--json"], input=commands, capture_output=True, env=env)
        assert p.returncode == code, (args, code, p.stdout, p.stderr)
        if commands:
            return list(map(json.loads, p.stdout.splitlines()))
        return json.loads(p.stdout or p.stderr)

    pe = Orders()
    local = pe.add("8b 41 04 89 51 08 c3")
    conflict = pe.add("48 8b 41 08 89 51 0a c3")
    helper = pe.add("8b 41 14 c3")
    caller, (site,) = pe.caller("48 89 d1", helper)
    killed, _ = pe.caller("48 89 d1 31 c9", helper)
    grouped, _ = pe.caller("8b 41 04 89 51 08", helper, local)
    pe.write(path)

    def view(at, *args):
        return run(f"--explain=context:{at:#x}", *args)

    def text(at):
        return " ".join(r["text"] for r in view(at)["lines"])

    assert "field[observed] arg1+$4 read32" in text(local), text(local)
    assert "field[overlap]" in text(conflict), text(conflict)
    assert f"arg2+$14 read32 via +0x{site:x}" in text(caller) and "field[via,possible]" in text(caller), text(caller)
    assert "arg2+$14" not in text(killed), text(killed)
    assert "call site" in text(caller) and "callers unqueried" in text(caller)
    assert not list(cache.rglob("*.qix"))
    group = view(grouped)["lines"]
    categories = [r["text"].split()[0].split("[")[0] for r in group[2:]]
    assert categories.count("field") >= 2 and categories.count("call") == 2, group
    assert categories == sorted(categories, key=["field", "call", "data"].index), categories
    assert [view(grouped, "--native-limit=1", f"--native-skip={i}")["lines"][0]
            for i in range(len(group))] == group
    whole = view(caller)["lines"]
    assert view(caller, "--detail=full")["lines"] == whole
    paged = []
    while True:
        page = view(caller, "--budget=tokens:1", f"--native-skip={len(paged)}")
        assert len(page["lines"]) == 1
        paged += page["lines"]
        if not page["limited"]:
            break
        assert page["next"] == {"skip": len(paged)} and len(paged) < len(whole)
    assert paged == whole
    first, second, again = run("--session", "--budget=tokens:24",
        commands=f"explain context:{caller:#x} 100\nnext\nexplain context:{caller:#x}\n".encode())
    assert first["lines"] == again["lines"] == whole[:2] and second["lines"] == whole[2:4]
    assert view(caller, "--budget=tokens:120", "--native-limit=1")["lines"] == whole[:1]
    run("--explain=context:1000", code=2)
    run("--explain=context:", code=3)
    for budget in ("tokens:0", "tokens:", "-1", "1", "tokens:4294967296"):
        run("--explain=entry", f"--budget={budget}", code=2)
    run("--header", "--budget=tokens:10", code=2)
    path.write_bytes(win_catalog()[0])
    assert "TOKEN_USED" in text(0x1000) and "TOKEN_UNREFERENCED" not in text(0x1000), text(0x1000)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
