"""Argument identity, explicit rebasing, overlap and capped call chains."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

from test_native_object_transfers import Orders
from test_native_stride import loop


def check(exe, root):
    path = root / "layout.dll"
    pe = Orders()
    load = pe.add("8b 41 08 c3")
    byte = pe.add("88 51 0a c3")
    both, (a, b) = pe.caller("48 89 cb 8b 41 04", load, "48 89 d9", byte)
    store = pe.add("89 51 08 c3")
    agreeing, _ = pe.caller("48 89 cb", load, "48 89 d9", store)
    collision, _ = pe.caller("48 89 cb 88 51 09", load, "48 89 d9", store)
    different, _ = pe.caller("48 89 d3", load, "48 89 d9", byte)
    same, _ = pe.caller("48 89 d3", load, "48 89 d9", load)
    overlap = pe.add("48 8b 41 08 89 51 0a c3")
    passed, (c,) = pe.caller("48 8d 4a 10", both)
    killed, _ = pe.caller("48 89 d1 31 c9", both)
    changed, _ = pe.caller("85 ff 74 03 48 89 d1", load)
    escaped, _ = pe.caller("ff d0", load)
    adjusted, _ = pe.caller("8b 41 04 48 8d 49 10", load)
    loaded, _ = pe.caller("48 8b 49 18", load)
    nested = pe.add("48 8b 41 08 8b 40 04 c3")
    twice, _ = pe.caller("48 89 cb", nested, "48 89 d9", nested)
    four, _ = pe.caller("48 8b 49 10", nested)
    for _ in range(2):
        four, _ = pe.caller("48 8b 49 10", four)
    deep = pe.add("48 8b 41 08 48 8b 40 08 8b 40 04 c3")
    for _ in range(3):
        deep, _ = pe.caller("48 8b 49 10", deep)
    index = pe.add("8b 44 91 08 c3")
    stride = pe.add(loop(body="8b 41 10"))
    partial, _ = pe.caller("66 89 d1", load)
    wrapped, _ = pe.caller("48 89 d1", passed)
    beyond, _ = pe.caller("48 89 d1", wrapped)
    repeated, _ = pe.caller("48 89 cb", load, "48 89 d9", load)
    pe.write(path)

    def view(at, *args):
        return json.loads(subprocess.check_output([exe, path, "--json", "--source-map=full",
                                                    f"--explain=layout:{at:#x}", *args]))

    def lines(at):
        return [line["text"] for line in view(at)["lines"]]

    def text(at):
        return "\n".join(lines(at))

    assert "observed arg1+$8 read32" in text(load)
    assert text(both).count("owners=3") == 3 and text(both).count("union candidate") == 2
    assert text(overlap).count("partial access") == 2
    assert text(agreeing).count("possible field_$8") == 2, text(agreeing)
    assert all("same offset/width in 2 bodies" in r["text"]
               for r in view(agreeing, "--detail=full")["lines"])
    for unrelated in (collision, different, same, twice, repeated):
        assert "field_$" not in text(unrelated), text(unrelated)
    assert "owners" not in text(different) and "union" not in text(different)
    assert "arg1+$8" in text(same) and "arg2+$8" in text(same) and "owners" not in text(same)
    assert "union" not in text(repeated) and len(lines(repeated)) == 2
    assert all("possible arg2" in t and "via" in t for t in lines(passed))
    assert "arg2+$18 read32" in text(passed) and "arg2+$1a write8" in text(passed)
    assert "arg1+$18 read32" in text(adjusted)
    assert "*(arg1+$18)" in text(loaded) and "pointer-use" in text(nested)
    assert "*(arg1+$8)" in text(nested) and "union" not in text(nested)
    assert len([t for t in lines(twice) if "read32" in t]) == 2
    assert all("via" in t and "union" not in t for t in lines(twice))
    assert any("read32" in t and t.count("*(") == 4 for t in lines(four)), view(four)
    assert "read32" not in text(deep) and "dereference limit" in str(view(deep)["coverage"]), view(deep)
    assert "index scale=4" in text(index) and "stride=" not in text(index)
    assert "stride=32" in text(stride)
    for bad in (changed, killed, partial, escaped):
        assert not lines(bad), (bad, lines(bad))
    assert view(escaped)["coverage"]["unresolved"]
    assert "write8" in text(wrapped)
    assert "write8" not in text(beyond) and "budget" in str(view(beyond)["coverage"]["unresolved"])
    page = view(passed)["lines"]
    assert page[1]["src"] == [[hex(c), hex(a), hex(load)]]
    assert page[2]["src"] == [[hex(c), hex(b), hex(byte)]]
    for n, line in enumerate(page):
        assert view(passed, "--native-limit=1", f"--native-skip={n}")["lines"] == [line]
    for other in (f"fields {both:#x}", f"explain {passed:#x}", f"explain layout:{same:#x}"):
        q = f"explain layout:{passed:#x} 100\n"
        raw = subprocess.check_output([exe, path, "--session", "--json", "--source-map=full"],
                                      input=(q+other+"\n"+q).encode())
        first, _, second = map(json.loads, raw.splitlines())
        assert first["lines"] == second["lines"] == page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
