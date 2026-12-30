"""Full-body projection preserves source PCs and every visible observer."""
from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile

from test_native_object_transfers import Orders
from test_native_query import program


def check_block_calls(exe, root):
    # Repeated calls to a named thunk cross JSON v2 block boundaries.
    # The first annotation begins well inside the first string.
    target, caller, slot = 0x1000, 0x1010, 0x2080
    thunk = b"\xff\x25" + struct.pack("<i", slot - target - 6)
    code = bytearray.fromhex("48 83 ec 28 89 11 89 51 04 89 51 08 89 51 0c")
    for arg in range(1, 32):
        code += b"\xb9" + struct.pack("<I", arg)
        code += b"\xe8" + struct.pack("<i", target - caller - len(code) - 5)
    code += bytes.fromhex("48 83 c4 28 c3")
    data, entries = program([thunk, code])
    assert entries == [target, caller]
    file = len(data) - 24
    data.extend(bytes(512 - 24))
    struct.pack_into("<IIII", data, 0x98 + 240 + 48, 512, 0x2000, 512, file)
    struct.pack_into("<II", data, 0x98 + 120, 0x2020, 40)
    struct.pack_into("<IIIII", data, file + 0x20, 0x2070, 0, 0, 0x20b0, slot)
    for off in (0x70, 0x80):
        struct.pack_into("<Q", data, file + off, 0x2090)
    struct.pack_into("<16s", data, file + 0x92, b"ReportCost")
    struct.pack_into("<16s", data, file + 0xb0, b"orders.dll")
    path = root / "calls.dll"
    path.write_bytes(data)
    def explain(version):
        return json.loads(subprocess.check_output([exe, path, "--explain=0x1010",
                                                   "--native-limit=100", "--json="+version]))
    for version in ("v1", "v2"):
        blocks = [line["text"] for line in explain(version)["lines"]]
        assert len(blocks) == 1 if version == "v1" else len(blocks) > 1, blocks
        assert sum(block.count("call +0x1000") for block in blocks) == 31, blocks
        for block in blocks:
            calls = [s for s in block.splitlines() if s.startswith("call +0x1000")]
            if calls:
                assert "ReportCost" in calls[0], calls
            if len(calls) >= 3:
                assert "ReportCost" not in calls[2], calls


def check(exe, root):
    check_block_calls(exe, root)
    path = root / "ordered.dll"
    pe = Orders()
    copy = "89 c8 "
    join = "85 ff 74 02 89 f3 "
    use = "89 c2 "
    finish = "31 c0 89 11 c3"
    through = pe.add(copy + join + use + finish)
    both = pe.add(copy + use + "85 ff 74 04 31 c0 eb 02 31 c0 89 11 c3")
    kept = [pe.add(copy + code + use + finish) for code in (
        "85 ff 74 02 89 f1 ",       # source changed on one edge
        "85 ff 74 02 89 f0 ",       # competing definition
        "85 ff 74 02 88 c3 ",       # partial observer
        "85 ff 74 02 88 d0 ",       # partial overwrite
        "48 8b 1f ",                # faultable read
        "89 1f ",                   # store
        "e8 60 00 00 00 ",          # unknown helper
    )]
    one = pe.add(copy + use + "85 ff 74 02 31 c0 89 11 c3")
    flags = pe.add("85 c9 74 06 0f 95 c0 89 11 c3 89 01 c3")
    once = pe.add("39 11 74 06 0f 95 c0 89 11 c3 89 01 c3")
    bypass = pe.add("85 ff 74 02 39 d1 74 06 0f 95 c0 89 11 c3 89 01 c3")
    live, short, alternate, low, add, mem_add = [pe.add(s) for s in (
        "48 8b 01 48 85 c0 74 03 89 10 c3 89 01 c3",
        "48 8b 01 48 85 c0 74 08 48 85 d2 74 03 89 10 c3 89 01 c3",
        "85 ff 74 03 48 8b 01 48 85 c0 74 03 89 10 c3 89 01 c3",
        "48 8b 01 85 c0 74 03 89 10 c3 89 01 c3",
        "48 83 c1 01 0f 92 c0 89 11 c3",
        "48 83 01 01 0f 92 c0 89 11 c3",
    )]
    boolean = pe.add("85 c9 0f 95 c0 89 11 c3")
    select = pe.add("85 c9 0f 45 d0 89 11 c3")
    always = pe.add("85 c9 0f 45 10 89 11 c3")
    store = "48 89 4c 24 10 "
    read = "48 8b 54 24 10 "
    replace = "48 89 54 24 10 "
    def leaf(ops):
        return pe.add("48 83 ec 28 " + ops + " 48 83 c4 28 c3")
    same_slot, other_slot, lost_reg, low_self, kill_all, kill_low = [pe.add(s) for s in (
        "48 83 ec 28 85 ff 74 07 48 89 4c 24 10 eb 05 48 89 4c 24 10 48 8b 54 24 10 48 89 d0 48 83 c4 28 c3",
        "48 83 ec 28 85 ff 74 07 48 89 4c 24 10 eb 05 48 89 74 24 10 48 8b 54 24 10 48 89 d0 48 83 c4 28 c3",
        "48 83 ec 28 85 ff 74 07 48 89 4c 24 10 eb 07 48 89 4c 24 10 89 f1 48 8b 54 24 10 48 89 d0 48 83 c4 28 c3",
        "48 83 ec 28 89 4c 24 10 85 ff 74 02 89 f3 8b 4c 24 10 48 89 c8 48 83 c4 28 c3",
        "48 83 ec 28 48 89 4c 24 10 85 ff 74 07 48 89 74 24 10 eb 05 48 89 54 24 10 48 8b 44 24 10 48 83 c4 28 c3",
        "48 83 ec 28 48 89 4c 24 10 85 ff 74 07 48 89 74 24 10 eb 04 89 54 24 10 48 8b 44 24 10 48 83 c4 28 c3",
    )]
    reload = leaf(store + join + read + "48 89 d0")
    dead = leaf(store + join + replace + "48 8b 44 24 10")
    escaped = [leaf(store + op + read + "48 89 d0") for op in (
        "48 8d 44 24 10 ",           # address taken
        "48 89 e0 ",                 # stack pointer copied elsewhere
        "c6 44 24 11 03 ",           # partial store
        "85 ff 74 05 " + replace,    # conditional alias
        "e8 50 00 00 00 ",           # unresolved call
        "89 37 ",                    # unknown pointer
        "85 ff 74 02 89 f1 ",        # stale stored register
    )]
    pair = pe.add("48 89 cb 48 89 d6 89 01 c3")
    chain = pe.add("48 89 cb 48 89 de 89 01 c3")
    stores = pe.add("48 89 01 48 89 51 08 89 11 c3")
    base = pe.add("48 8b 09 48 8b 51 08 89 11 c3")
    sparse = pe.add("48 89 01 48 89 51 10 89 11 c3")
    diamond = "85 ff 74 06 89 f3 89 c8 eb 04 89 f3 "
    phi = pe.add(diamond + copy + use + finish)
    disagree = pe.add(diamond + "89 f0 " + use + finish)
    observer = pe.add(diamond + copy + use + "88 c0 " + finish)
    separate = leaf(store + "48 8b 44 24 18 " + replace + "48 8b 44 24 10")
    groups = [pe.add(code) for code in ["0f 29 31 0f 29 79 10 c3","c5 fc 10 01 c5 fc 10 49 20 c3","48 8d 4c 24 20 48 8d 54 24 30 48 89 0a c3","48 8d 4c 24 20 48 8d 51 30 48 89 0a c3","b9 03 00 00 00 31 d2 89 0f c3","b9 03 00 00 00 31 d2 0f 95 07 c3","0f 29 31 0f 11 79 10 c3","c5 fc 10 01 c5 fc 10 41 20 c3"]]
    pe.write(path)

    def rows(at, mode="full"):
        result = json.loads(subprocess.check_output([exe, path, "--json", f"--explain={at:#x}",
                                                     "--detail=" + mode, "--source-map=full"]))
        return [(text.strip(), [int(v, 16)-at for v in source])
                for line in result["lines"]
                for text, source in zip(line["text"].splitlines(), line["src"], strict=True)]

    assert ("edx=ecx;", [6, 12, 14]) in rows(phi), rows(phi)
    for at in (disagree, observer):
        assert ("edx=eax;", [14]) in rows(at), rows(at)
    assert ("[rsp+$10]=rcx;", [4]) in rows(separate), rows(separate)
    assert ("edx=ecx;", [0, 8]) in rows(through), rows(through)
    assert ("edx=ecx;", [0, 2]) in rows(both), rows(both)
    for at in kept + [one]:
        assert any(s == [0] and "eax=ecx" in t for t, s in rows(at)), (at, rows(at))
    assert ("if(flags=test(ecx);!ZF){", [0, 2]) in rows(flags), rows(flags)
    assert ("if(flags=cmp32(mem32[rcx],edx);!ZF){", [0, 2]) in rows(once), rows(once)
    assert sum(t.count("mem32[rcx]") for t, _ in rows(once)) == 1
    assert ("if(!ZF){", [6]) in rows(bypass), rows(bypass)
    assert ("if((rax=[rcx])){", [0, 3, 6]) in rows(live), rows(live)
    assert sum("[arg1]" in t and "mem64" in t for t, _ in rows(short)) == 1, rows(short)
    assert ("if(rax){", [7, 10]) in rows(alternate), rows(alternate)
    assert ("if(eax){", [3, 5]) in rows(low) and ("rax=[rcx];", [0]) in rows(low)
    assert ("rcx,flags=add(rcx,1);", [0]) in rows(add)
    assert any("add_flags64" in t for t, _ in rows(mem_add))
    assert ("al = bool(ecx);", [0, 2]) in rows(boolean), rows(boolean)
    assert any("?" in t and s == [0, 2] for t, s in rows(select)), rows(select)
    assert not any("?" in t for t, _ in rows(always)), rows(always)
    assert ("rdx=rcx;", [8, 15, 20]) in rows(same_slot), rows(same_slot)
    for at in other_slot, lost_reg:
        assert any(t == "rdx=[rsp+$10];" for t, _ in rows(at)), rows(at)
    assert ("rcx=u32(ecx);", [4, 14]) in rows(low_self), rows(low_self)
    assert ("[rsp+$10]=rsi;", [4, 13]) in rows(kill_all), rows(kill_all)
    assert ("[rsp+$10]=rdx;", [4, 20]) in rows(kill_all), rows(kill_all)
    assert ("[rsp+$10]=rcx;", [4]) in rows(kill_low), rows(kill_low)
    assert ("rdx=rcx;", [4, 15]) in rows(reload), rows(reload)
    assert ("[rsp+$10]=rdx;", [4, 15]) in rows(dead), rows(dead)
    for at in escaped:
        assert not any(t == "rdx=rcx;" for t, _ in rows(at)), (at, rows(at))
        assert any("[rsp+$10]" in t for t, _ in rows(at)), (at, rows(at))
    assert ("rbx,rsi=rcx,rdx;", [0, 3]) in rows(pair), rows(pair)
    assert ("[rcx+$0..$8]=rax,rdx;", [0, 3]) in rows(stores), rows(stores)
    for at in (chain, base, sparse):
        assert not any(s == [0, 3] for _, s in rows(at)), rows(at)
    aligned, vex, addresses, dependency, zero, live_zero, alignment, repeated = groups
    assert ("aligned128[rcx+$0..$10]=xmm6,xmm7;", [0, 3]) in rows(aligned)
    assert ("ymm0,ymm1={mem256[rcx+$0..$20]};", [0, 4]) in rows(vex)
    assert ("rcx,rdx=rsp+$20,rsp+$30;", [0, 5]) in rows(addresses)
    assert ("ecx,edx=3,0;", [0, 5]) in rows(zero)
    for at in (dependency, live_zero, alignment, repeated):
        assert len(rows(at)[0][1]) == 1, (at, rows(at))
    for at in (through, both, dead, reload, pair, stores, phi, aligned, vex, addresses, zero):
        plan = f"explain detail=full {at:#x} 100\n"
        short = f"explain {at:#x} 100\n"
        for commands in (plan+short+plan, short+plan+short):
            result = subprocess.check_output([exe, path, "--session", "--json", "--source-map"],
                input=commands.encode())
            a, b, c = map(json.loads, result.splitlines())
            assert a["lines"] == c["lines"] and a["coverage"] == c["coverage"] and b["lines"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
