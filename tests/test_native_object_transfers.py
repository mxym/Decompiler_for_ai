"""Static Win64 field queries over explicitly prepared call arguments."""
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_query import program


class Orders:
    """Build a PE with separate leaf and nonvolatile-save unwind entries."""

    def __init__(self):
        self.code = []
        self.unwind = []
        self.next = 0x1000
        self.add("c3")  # executable entry

    def add(self, body, proof=0):
        at = self.next
        code = bytes.fromhex(body) if isinstance(body, str) else body
        self.code.append(code)
        self.unwind.append(proof)
        self.next += (len(code)+15) & ~15
        return at

    def caller(self, *parts, tail=False, valid=True, home=False):
        start = self.next
        code = bytearray() if tail else bytearray.fromhex("53 48 83 ec 20")
        if home:
            code = bytearray.fromhex("48 89 4c 24 08 48 83 ec 28")
        sites = []
        for part in parts:
            if isinstance(part, str):
                code.extend(bytes.fromhex(part))
            else:
                site = start+len(code)
                sites.append(site)
                code.append(0xe9 if tail else 0xe8)
                code.extend(struct.pack("<i", part-site-5))
        if not tail:
            code.extend(bytes.fromhex("48 83 c4 28 c3" if home else "48 83 c4 20 5b c3"))
        proof = 12 if home else 0 if tail else 4
        return self.add(code, proof if valid else None), sites

    def write(self, path):
        data, _ = program(self.code)
        pdata, size = struct.unpack_from("<II", data, 0x98+136)
        raw = len(data)-size
        data.extend(bytes((1, 0, 0, 0, 1, 5, 2, 0, 5, 0x32, 1, 0x30, 1, 9, 1, 0, 9, 0x42, 0, 0)))
        for offset in (8, 16):
            struct.pack_into("<I", data, 0x98+240+40+offset, size+20)
        for i, at in enumerate(self.unwind):
            if at is not None:
                struct.pack_into("<I", data, raw+i*12+8, pdata+size+at)
        path.write_bytes(data)


def check(exe, root):
    path = root/"orders.dll"
    pe = Orders()
    price = pe.add("8b 41 0c c3")
    pair = pe.add("8b 41 0c 03 42 10 c3")
    store = pe.add("89 51 0c c3")
    both_args = pe.add("8b 42 0c 89 41 0c c3")
    select = pe.add("45 85 c0 48 0f 45 ca 8b 41 08 c3")
    no_proof = pe.add("8b 41 0c c3", None)
    last = pe.add("90 "*380+"8b 41 0c c3")
    long = pe.add("90 "*381+"8b 41 0c c3")
    local = "8b 41 04 "
    copy = "48 89 d1 "
    save, restore = "48 89 cb ", "48 89 d9 "
    load = "48 8b 49 08 "
    heads = []

    def case(*parts, via=(), **options):
        ip, calls = pe.caller(*parts, **options)
        heads.append((ip, calls, via))
        return ip, calls

    first, (site,) = case(local+copy, price, via=["arg2+0xc read32"])
    case(local+"48 8d 4a 18 ", price, via=["arg2+0x24 read32"])
    case(local+"48 8d 4a f8 ", price, via=["arg2+0x4 read32"])
    case(local+"48 83 c1 08 ", store, via=["arg1+0x14 write32"])
    case(local+copy, price, tail=True, via=["arg2+0xc read32"])
    case(local+"49 89 ca "+copy+"4c 89 d2 ", pair, via=["arg2+0xc read32", "arg1+0x10 read32"])
    case(local+copy, pair, via=["arg2+0xc read32"])  # unchanged RDX is not an explicit argument
    case(save+local+restore+"48 89 da", both_args,
         via=[f"arg1+0xc read/write32 write@+{both_args+3:x}"])
    case(local+copy+"90 "*5, last, via=["arg2+0xc read32"])
    case(local+copy, long)
    case(local+copy, no_proof)
    case(local+copy, price, valid=False)
    case(local+copy+"90 "*6, price)
    case(local+"48 89 c9 ", price)
    case(local+"48 8d 09 ", price)
    case(local+"48 83 c1 00 ", price)
    case(local+"48 89 ca 99 ", pair)  # CDQ implicitly replaces EDX
    for suffix in ("b1 00", "89 d1", "31 c9", "85 d2 74 00", "48 0f 45 c8", "ff d0"):
        case(local+copy+suffix, price)

    # A fresh chain can have unrelated reads in the same caller. Its
    # entire set of links must be unique, ordered and free from writes.
    child = "*(arg1+0x8)"
    case(local+load, price, via=[child+"+0xc read32"])
    case(local+load+"48 83 c1 04", price, via=[child+"+0x10 read32"])
    case(local+load+"48 8b 49 10", store, via=["*("+child+"+0x10)+0xc write32"])
    case(local+load+"41 8b 12", price, via=[child+"+0xc read32"])
    # The helper's first register holds the child, and the next one
    # holds the original first input. The paths must never collide.
    mixed = "48 89 ca "+load
    case(local+mixed, pair, via=[child+"+0xc read32", "arg1+0x10 read32"])
    case(local+mixed+"48 83 c1 04", pair, via=[child+"+0x10 read32", "arg1+0x10 read32"])
    case(local+mixed+"41 89 02", pair, via=["arg1+0x10 read32"])
    case(local+"49 89 d2 49 8b 52 08 4c 89 d1", pair, via=["arg2+0xc read32", "*(arg2+0x8)+0x10 read32"])
    case(local+mixed, select, via=[f"(cmovnz@+0x{select+3:x} ? arg1+0x8 : {child}+0x8) read32"])
    # A previous local field was discovered by reloading an incoming
    # home. The next call has one child argument and no live root inputs.
    read_home = "48 8b 44 24 30 8b 40 04 "
    pass_home = "48 8b 4c 24 30 "+load+"31 d2 45 31 c0 45 31 c9"
    case(read_home+pass_home, price, home=True, via=[child+"+0xc read32"])
    case(read_home+"c6 44 24 37 00 "+pass_home, price, home=True)
    case(local+"48 8b 41 08 "+load, price)
    case(local+"8b 41 0b "+load, price)
    case(local+"48 8b 0c d1 ", price)
    case(local+load+"48 89 ca ", price)
    for suffix in ("41 89 02", "89 42 18", "f3 a4", "b1 00", "ff d0", "85 c0 74 00", "90 "*6):
        case(local+load+suffix, price)

    repeated, sites = pe.caller(save+local, *([restore, price]*7))
    overflow, _ = pe.caller(save+local, *([restore, price]*40))
    combined, both = pe.caller(save+local+restore, price, restore, pair)
    siblings, sibling_sites = pe.caller(save+local+"48 89 da 48 8b 4b 08", pair, "48 89 da 48 8b 4b 18", pair)
    conditional, _ = pe.caller(save+local+"48 89 c8 45 85 c0 48 0f 45 c2 8b 40 08 "+restore, price)
    targets = [pe.add(f"8b 41 {off:02x} c3") for off in range(8, 44, 4)]
    many, _ = pe.caller(save+local, *(v for helper in targets for v in (restore, helper)))
    pe.write(path)

    def run(commands, *args):
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off", *args],
                                      env=dict(os.environ, DFA_CACHE=str(root/"cache")),
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        rows = list(map(json.loads, raw.splitlines()))
        assert len(rows) == len(commands) and all("error" not in row for row in rows), rows
        return rows

    answers = run([f"fields {ip:x}" for ip, _, _ in heads])
    for (ip, calls, expected), row in zip(heads, answers):
        lines = [line["text"] for line in row["lines"]]
        assert lines[0] == "arg1+0x4 read32", (hex(ip), row)
        assert [s for s in lines if " via " in s] == [f"{s} via +0x{calls[0]:x}" for s in expected], (hex(ip), row)

    a, b, c = run([f"fields {ip:x} 128" for ip in (repeated, combined, many)])
    assert len(a["lines"]) == 2 and f"at +0x{sites[0]:x} x7" in a["scope"], a
    assert [line["text"] for line in b["lines"]] == [
        "arg1+0x4 read32", f"arg1+0xc read32 via +0x{both[0]:x} x2"], b
    assert "partial: callee budget" in c["scope"] and len(c["lines"]) == 9, c
    d, e = run([f"fields {overflow:x} 128", f"fields {conditional:x} 128"])
    assert "partial: callee budget" in d["scope"] and " x32" in d["scope"] and len(d["lines"]) == 2, d
    assert len(e["lines"]) == 3 and " via " in e["lines"][1]["text"] and "cmovnz@" in e["lines"][2]["text"], e
    # Alternate a mixed transfer and an ordinary cached call to the
    # same target. Each nested path retains its own access and call site.
    f, g, h = run([f"fields {ip:x} 128" for ip in (siblings, combined, siblings)])
    assert f == h and g == b, (f, g, h)
    assert [line["text"] for line in f["lines"] if " via " in line["text"]] == [
        f"*(arg1+0x8)+0xc read32 via +0x{sibling_sites[0]:x}",
        f"arg1+0x10 read32 via +0x{sibling_sites[0]:x} x2",
        f"*(arg1+0x18)+0xc read32 via +0x{sibling_sites[1]:x}"], f

    # The via row belongs to the helper and can be inspected by its own
    # instruction address. It must not change cached bodies or assembly.
    ip = f"{first:x}"
    before, p, q, raw, after, whole = run([f"explain {ip}", f"fields {ip} 1", "next", "asm @1 1",
                                          f"explain {ip}", f"fields {ip}"])
    assert before == after and " via " not in str(before["lines"]), (before, after)
    assert p["lines"]+q["lines"] == whole["lines"] == answers[0]["lines"]
    assert q["lines"][0]["rva"] == price and q["lines"][0]["text"] == f"arg2+0xc read32 via +0x{site:x}", q
    assert raw["lines"][0]["rva"] == price, raw
    again, body = run([f"fields {ip}", f"explain {ip}"])
    assert again == whole and body == before
    project = root/"orders.dfa"
    project.write_text(f"Order+4 u32 id\n{ip} u32 check(Order* a, Order* b)\n", encoding="utf8")
    typed, = run([f"fields {ip}"], "--project="+str(project))
    assert [line["text"] for line in typed["lines"]] == ["a->id +0x4 read32"], typed


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] explicit Win64 object transfers, aliases and paging")
