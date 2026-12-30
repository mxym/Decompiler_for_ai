"""Check each entry and edge in statically recovered multi-way branches."""
from pathlib import Path
import json
import random
import re
import struct
import subprocess
import sys
import tempfile

from test_native_paths import expected, generate, reconstruct
from test_native_query import program


def multiway(seed):
    rng = random.Random(seed)
    local = generate(seed)
    # Numbering starts at one so store zero marks the entry. Keep default
    # and case destinations in the map, including repeated selectors.
    edges = [None, "ret"]
    for edge in local:
        if isinstance(edge, tuple):
            edge = (edge[0], edge[1]+2)
        elif isinstance(edge, int):
            edge += 2
        edges.append(edge)
    count = rng.randrange(2, min(18, len(edges)-1))
    dests = rng.sample(range(2, len(edges)), count)
    if seed % 3 == 1:
        dests[0] = dests[-1]
    if seed % 4 == 0:
        dests[-1] = 1
    body = bytearray(b"\xc7\x01\x65\x00\x00\x00\x83\xfa")
    body.append(count-1)
    body += bytes.fromhex("0f 87 12000000 4c 8d 0d 00000000 89 d2 49 63 04 91 4c 01 c8 ff e0")
    assert len(body) == 33
    address, fixups = {}, []
    for i, edge in enumerate(edges[1:], 1):
        address[i] = len(body)
        body += b"\xc7\x01" + struct.pack("<I", 101+i)
        if edge == "ret":
            body.append(0xc3)
        elif edge != "next":
            if isinstance(edge, tuple):
                equal, edge = edge
                body += b"\x41\x81\xf8" + struct.pack("<I", 301+i)
                body += bytes((15, 132 if equal else 133))
            else:
                body.append(0xe9)
            fixups.append((len(body), edge))
            body += bytes(4)
    for pos, dest in fixups:
        struct.pack_into("<i", body, pos, address[dest]-pos-4)
    base = len(body)
    struct.pack_into("<i", body, 18, base-22)
    for k in dests:
        body += struct.pack("<i",address[k]-base)
    return body, edges, address, dests


def check_table(case, ip, text, compact):
    _, edges, address, dests = case
    # Treat dispatch as a terminator and check every label as a separate
    # entry. A table with aliases must retain every original selector.
    table = re.search(r"switch \(edx at \+0x([0-9a-f]+)\) \{ ([^}]+) \}", text)
    assert table and int(table[1], 16) == ip+6, text[:280]
    slots, default = {}, None
    for group in re.split(r",\s+", table[2]):
        key, value = group.strip().split(":+0x")
        if key == "default":
            assert default is None
            default = int(value, 16)
            continue
        if key.startswith("["):
            assert key.endswith("]")
            key = key[1:-1]
        for segment in key.split(","):
            bounds = segment.split("..")
            for selector in range(int(bounds[0]), int(bounds[-1])+1):
                assert selector not in slots
                slots[selector] = int(value, 16)
    assert default == ip+address[1]
    assert slots == {i: ip+address[k] for i,k in enumerate(dests)}, slots
    for k in set(dests) | {1}:
        assert re.search(rf"(?m)^ *L{ip+address[k]:x}:\s*(?:(?:do|while \(true\)) \{{\s*)*mem32\[rcx\] *= *{101+k}\b", text), k
    # A marker at each dispatch instruction makes their order and
    # execution on the in-range path testable with the same parser.
    # Only a closed loop of cases can discard the computed RAX here.
    # A reachable return could expose it. Compute this from the generated
    # graph, independently of the decompiler, excluding the default edge.
    folded = compact and "image+" not in text
    prefix = ""
    if folded:
        for dest in set(dests):
            assert (None, None) not in expected([dest]+edges[1:], set()).values()
        prefix = "".join(f"mem32[rcx]={i}\n" for i in range(201, 205))
    part = text[:table.start()]+prefix+"mem32[rcx]=205\nret"+text[table.end():]
    for i, pattern in enumerate((r"r9 *= *image\+0x[0-9a-f]+;?", r"rdx *= *u32\(edx\);?",
            r"rax *= *i32\((?:mem32)?\[r9\+rdx\*4\]\);?", r"(?:asm \{ )?add rax, r9(?: \})?")):
        part, count = re.subn(pattern, f"mem32[rcx]={201+i}", part)
        assert count == (0 if folded else 1), pattern
    guard = f"u32(edx) > {len(dests)-1}"
    part = part.replace(guard, "r8d != 301").replace(guard.replace(">", "<="), "r8d == 301")
    want = {0: (~0, ~0), ~0: (100, 1), 104: (None, None)}
    want.update({i: (i+1, i+1) for i in range(100,104)})
    for dest in set(dests) | {1}:
        more = expected([dest]+edges[1:], set())
        del more[0]
        want.update(more)
    actual = reconstruct(part)
    assert actual == want, (set(actual.items()) ^ set(want.items()))


def check(exe, path):
    cases = [multiway(seed) for seed in range(192)]
    data, addresses = program([case[0] for case in cases])
    path.write_bytes(data)
    commands = [f"{mode} rva:{ip:x} 4096" for ip in addresses for mode in ("explain", "explain detail=full")]
    raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=60)
    lines = raw.splitlines()
    assert len(lines) == len(commands)
    jumps = [0, 0]
    for i, line in enumerate(lines):
        reply = json.loads(line)
        assert not reply.get("error") and not reply.get("limited"), reply
        text = "\n".join(x["text"] for x in reply["lines"])
        jumps[i % 2] += text.count("goto ")
        try:
            check_table(cases[i//2], addresses[i//2], text, i % 2 == 0)
        except Exception as error:
            raise AssertionError((i//2, commands[i], text)) from error
    assert jumps[0] < jumps[1], jumps


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"dispatch.dll")
