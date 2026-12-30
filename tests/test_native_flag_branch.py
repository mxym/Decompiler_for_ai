"""Check counted and bit-mask branches against x86 flags. Fixtures are never run."""
from itertools import product
import operator
from pathlib import Path
import random
import re
import struct
import sys
import tempfile

from test_native_integer_select import guarded
from test_native_paths import expected, reconstruct
from test_native_query import program
from test_native_state_dispatch import listing, query


def signed(value, bits):
    return value-(1 << bits) if value & (1 << (bits-1)) else value


def taken(old, amount, sub, bits, cc):
    sign, mask = 1 << (bits-1), (1 << bits)-1
    rhs = amount & mask
    result = (old-rhs if sub else old+rhs) & mask
    zf, sf = result == 0, bool(result & sign)
    cf = old < rhs if sub else old+rhs > mask
    of = bool(((old ^ rhs) if sub else ~(old ^ rhs)) & (old ^ result) & sign)
    return {0x72: cf, 0x73: not cf, 0x76: cf or zf, 0x77: not (cf or zf),
            0x7c: sf != of, 0x7d: sf == of, 0x7e: zf or sf != of, 0x7f: not zf and sf == of}[cc]


def steps(exe, path):
    samples = []
    for bits, memory, operation in product((8, 16, 32, 64), (False, True),
                                            ("inc", "dec", "add1", "add-1", "sub1", "sub-1")):
        prefix = {8: "", 16: "66", 32: "", 64: "48"}[bits]
        one = operation in ("inc", "dec")
        sub = operation == "dec" or operation.startswith("sub")
        amount = -1 if "-1" in operation else 1
        op = ("fe" if bits == 8 else "ff") if one else ("80" if bits == 8 else "83")
        modrm = (0x41 if memory else 0xc1) + ((8 if one else 40) if sub else 0)
        code = prefix + op + f"{modrm:02x}" + ("08" if memory else "")
        if not one:
            code += "ff" if amount < 0 else "01"
        target = f"mem{bits}[rcx+8]" if memory else {8: "cl", 16: "cx", 32: "ecx", 64: "rcx"}[bits]
        for cc in (0x72, 0x73, 0x76, 0x77, 0x7c, 0x7d, 0x7e, 0x7f):
            if (one and cc < 0x7c) or (sub and amount == -1 and cc in (0x76, 0x77)):
                continue
            samples.append((code+f"{cc:02x}02", bits, target, amount, sub, cc))
    data, entries = program([guarded(item[0]) for item in samples])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    operators = {"==": operator.eq, "!=": operator.ne, ">": operator.gt,
                 ">=": operator.ge, "<": operator.lt, "<=": operator.le}
    for (code, bits, target, amount, sub, cc), reply in zip(samples, replies, strict=True):
        text = listing(reply)
        # In this shape the conditional write is on the fallthrough path.
        m = re.search(r"if \((.*) ([!<>=]+) (-?\d+)\) \[rdx\]=eax", text)
        assert m, (code, text)
        cast = m[1][:1] if m[1][:1] in ("u", "i") else ""
        update = target + ("--" if sub == (amount == 1) else "++")
        assert m[1] == (f"{cast}{bits}({update})" if cast else update), (code, text)
        assert text.count(update) == 1, (code, text)
        sign = 1 << (bits-1)
        inputs = range(256) if bits == 8 else (0, 1, 2, sign-1, sign, sign+1, 2*sign-2, 2*sign-1)
        for x in inputs:
            shown = operators[m[2]](signed(x, bits) if cast == "i" else x, int(m[3]))
            assert shown != taken(x, amount, sub, bits, cc), (code, x, text)


def paths(exe, path):
    cases = [
        ("01 c8 ff c9 7f fa", "} while (i32(ecx--) > 1)"),
        ("66 0f 38 17 c1 72 02", "if ((~xmm0 & xmm1) != 0) [rdx]=eax"),
        ("66 0f 38 17 c0 75 02", "if (xmm0 == 0) [rdx]=eax"),
        ("c4 e2 7d 17 d0 74 02", "if ((ymm2 & ymm0) != 0) [rdx]=eax"),
        ("c5 f9 98 c1 75 02", "if (u8(k0 | k1) == 0) [rdx]=eax"),
        ("c5 f8 98 c1 74 02", "if (u16(k0 | k1) != 0) [rdx]=eax"),
        ("c4 e1 f9 98 c0 75 02", "if (u32(k0) == 0) [rdx]=eax"),
        ("c4 e1 f8 98 c1 74 02", "if ((k0 | k1) != 0) [rdx]=eax"),
        # Keep mixed flag origins, an independent reader, a second entry,
        # an atomic write and accesses with unusual address semantics.
        ("ff c9 72 02", "!CF"),
        ("ff c9 7e 00 0f 90 c0", "dec ecx"),
        ("66 0f 38 17 c1 72 00 0f 92 c1", "ptest xmm0, xmm1"),
        ("85 d2 75 02 ff c9 7e 02", "dec ecx"),
        ("f0 ff 49 04 7f 02", "lock dec dword ptr [rcx+4]"),
        ("64 ff 49 04 7f 02", "dec dword ptr fs:[rcx+4]"),
        ("67 ff 49 04 7f 02", "dec dword ptr [ecx+4]"),
        ("66 0f 38 17 09 74 02", "ptest xmm1, [rcx]"),
        ("c4 e2 7d 0e c1 75 02", "vtestps ymm0, ymm1"),
    ]
    data, entries = program([guarded(code) for code, _ in cases])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, expected), reply in zip(cases, replies, strict=True):
        assert expected in listing(reply), (code, expected, listing(reply))
    commands = ["explain entry 64", "explain detail=full entry 64", "asm func:entry 64"]
    brief, detail, raw = query(exe, path, commands)
    assert listing(brief) == listing(replies[0]) and "dec ecx" in listing(raw)
    assert query(exe, path, commands[::-1])[::-1] == [brief, detail, raw]
    n = len(listing(brief).splitlines())
    pages = query(exe, path, ["explain entry 1"]+["next"]*(n-1))
    assert "\n".join(x["lines"][0]["text"] for x in pages) == listing(brief)
    latch = next(p["lines"][0] for p in pages if "while" in p["lines"][0]["text"])
    assert latch["rva"] == entries[0]+7, latch

    # The guard and its single action must still be present when the
    # caller selects the CALL directly, including the argument setup.
    data, entries = program([guarded("ff 49 04 7f 08 48 89 ca e8 0e 00 00 00"), bytes.fromhex("31 c0 c3")])
    path.write_bytes(data)
    commands = [f"explain call:rva:{entries[0]+13:x} 1", "explain entry 64"]
    site, body = query(exe, path, commands)
    assert site["lines"][0]["rva"] == entries[0]+8, site
    assert "if (" in site["lines"][0]["text"] and "rdx" in site["lines"][0]["text"], site
    assert query(exe, path, commands[::-1])[::-1] == [site, body]


def iterators(exe, path):
    samples = []
    for bits, delta, side, cc in product((32, 64), (1, -1), ("left", "right", "constant"),
                                         (0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x7c, 0x7d, 0x7e, 0x7f)):
        prefix = "48" if bits == 64 else ""
        dst, other = ("rcx", "rdx") if bits == 64 else ("ecx", "edx")
        compare = {"left": "39 d1", "right": "39 ca", "constant": "83 f9 ff"}[side]
        lea = "8d 49 " + ("01" if delta == 1 else "ff")
        code = f"{prefix}{compare} {prefix}{lea} {cc:02x} 02"
        samples.append((code, bits, dst, other, side, delta, cc))
    data, entries = program([guarded(item[0]) for item in samples])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, bits, dst, other, side, delta, cc), reply in zip(samples, replies, strict=True):
        text = listing(reply)
        update = dst + ("++" if delta == 1 else "--")
        mask = (1 << bits)-1
        left, right = (other, update) if side == "right" else (update, other)
        if cc not in (0x74, 0x75):
            cast = ("i" if cc >= 0x7c else "u") + str(bits)
            left, right = f"{cast}({left})", f"{cast}({right})"
        if side == "constant":
            right = "-1" if cc >= 0x7c else hex(mask)
        relation = {0x72: ">=", 0x73: "<", 0x74: "!=", 0x75: "==", 0x76: ">", 0x77: "<=",
                    0x7c: ">=", 0x7d: "<", 0x7e: ">", 0x7f: "<="}[cc]
        assert f"if ({left} {relation} {right}) [rdx]=eax" in text, (code, text)
        assert text.count(update) == 1, (code, text)

    fixtures = [
        ("80 39 00 48 8d 49 01 74 02", "if (mem8[rcx++] != 0)"),
        ("48 85 c9 48 8d 49 ff 7e 02", "if (i64(rcx--) > 0)"),
        ("48 39 c9 48 8d 49 01 74 02", "rcx=rcx+1"),  # repeated operand
        ("48 39 09 48 8d 49 01 74 02", "rcx=rcx+1"),  # address alias
        ("83 f9 07 48 8d 49 01 74 02", "rcx=rcx+1"),  # different widths
        ("48 83 f9 07 8d 49 01 74 02", "ecx=rcx+1"),
        ("48 83 f9 09 48 8d 49 01 72 00 0f 92 c0", "rcx=rcx+1"),  # live CF
        ("85 d2 75 04 48 83 f9 09 48 8d 49 01 72 02", "rcx=rcx+1"),  # bypass CMP
        ("85 d2 75 08 48 83 f9 09 48 8d 49 01 72 02", "rcx=rcx+1"),  # bypass LEA
    ]
    data, entries = program([guarded(code) for code, _ in fixtures])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, needle), reply in zip(fixtures, replies, strict=True):
        assert needle in listing(reply), (code, listing(reply))


def encode_graph(graph, compare, step):
    body = bytearray()
    assert len(compare) == 3 and len(step) == 4
    for i, edge in enumerate(graph):
        body += b"\xc7\x01" + struct.pack("<I", 101+i)
        if edge == "ret":
            body.append(0xc3)
            continue
        equal, dest = edge
        body += compare + struct.pack("<I", 301+i)
        body += step
        body += bytes([15, 132 if equal else 133]) + struct.pack("<i", 23*(dest-i-1))
    return body


def graph_paths(exe, path):
    # All blocks except RET write a unique value, compare the old
    # iterator, then increment it before either successor is selected.
    # Check both outcomes of every comparison in the recovered graph.
    graphs = []
    for seed in range(128):
        rng = random.Random(seed)
        n = rng.randrange(6, 19)
        graph = [(bool(rng.getrandbits(1)), rng.choice([j for j in range(n) if j != i]))
                 for i in range(n-1)]+["ret"]
        graphs.append(graph)
    compare = bytes.fromhex("41 81 f8")
    data, entries = program([encode_graph(g, compare, bytes.fromhex("45 8d 40 01")) for g in graphs])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 4096" for ip in entries])
    for graph, row in zip(graphs, replies, strict=True):
        text = listing(row)
        assert text.count("r8d++") == len(graph)-1, text
        assert reconstruct(text.replace("r8d++", "r8d")) == expected(graph, set()), text

    # Replace each LEA with a load of the next value. Every edge must
    # still refer to the decision on the old value, through both raw
    # flag branches and decisions saved for the loop latch.
    data, entries = program([encode_graph(g, compare, bytes.fromhex("44 8b 41 04")) for g in graphs])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 4096" for ip in entries])
    saved = 0
    for graph, row in zip(graphs, replies, strict=True):
        text = listing(row)
        assert text.count("r8d=[rcx+4]") == len(graph)-1, text
        saved += text.count("cond=")
        assert reconstruct(before_load(text)) == expected(graph, set()), text
    assert saved

    # A store overwrites the location tested by the comparison. The
    # first latch uses the snapshot. SETZ after the final loop must
    # keep its original CMP, as must a branch past the first snapshot.
    graph = [(False, 5), (True, 0), (False, 5), (False, 4), (False, 3), "ret"]
    sample = encode_graph(graph, bytes.fromhex("81 79 04"), bytes.fromhex("44 89 41 04"))
    observer = sample[:-1] + bytes.fromhex("0f 94 c0 c3")
    bodies = [observer]
    for offset in (13, 17):
        bypass = sample.copy()
        struct.pack_into("<i", bypass, 19, offset)
        bodies.append(bypass)
    data, entries = program(bodies)
    path.write_bytes(data)
    live, *bypassed = map(listing, query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries]))
    assert "cond=mem32[rcx+4] != 302\n [rcx+4]=r8d\n} while (!cond)" in live, live
    assert "cmp dword ptr [rcx+4], 305" in live and "setz al" in live, live
    for text in bypassed:
        assert "cmp dword ptr [rcx+4], 302" in text and "!= 302" not in text, text


def before_load(text):
    lines = text.splitlines()
    result = []
    pos = 0
    while pos < len(lines):
        line = lines[pos].strip()
        test = re.fullmatch(r"(cmp r8d, |cond=r8d != )(\d+)", line)
        if not test:
            result.append(line)
            pos += 1
            continue
        assert lines[pos+1].strip() == "r8d=[rcx+4]", lines[pos:pos+3]
        value = test[2]
        edge = lines[pos+2].strip()
        if test[1].startswith("cond"):
            assert edge in ("} while (cond)", "} while (!cond)"), edge
            edge = edge.replace("!cond", f"r8d == {value}").replace("cond", f"r8d != {value}")
        elif direct := re.fullmatch(r"j(n?)z (L[0-9a-f]+)", edge):
            op = "!=" if direct[1] else "=="
            edge = f"if (r8d {op} {value}) goto {direct[2]}"
        else:
            assert "ZF" in edge, edge
            edge = edge.replace("!ZF", f"r8d != {value}").replace("ZF", f"r8d == {value}")
        result.append(edge)
        pos += 3
    return "\n".join(result)


def scans(exe, path):
    cases = [
        ("48 3b 41 08 48 8d 49 08 72 f6", "while (u64(rax) < u64([rcx+=8])) {}"),
        ("48 3b 41 f8 48 8d 49 f8 73 f6", "while (u64(rax) >= u64([rcx-=8])) {}"),
        ("80 39 00 48 8d 49 01 75 f7", "while (mem8[rcx++] != 0) {}"),
        ("3b 44 8a 04 48 8d 49 01 74 f6", "while (eax == [rdx+(++rcx)*4]) {}"),
        ("3b 04 8a 48 8d 49 ff 74 02", "if (eax != [rdx+(rcx--)*4])"),
        ("48 3b 44 ca 10 48 8d 49 02 72 02", "if (u64(rax) >= u64([rdx+(rcx+=2)*8]))"),
        ("48 3b 41 08 48 8d 49 04 72 f6", "rcx=rcx+4"),  # different stride
        ("48 39 49 08 48 8d 49 08 72 f6", "rcx=rcx+8"),  # address and value
        ("3b 44 89 04 48 8d 49 01 74 02", "rcx=rcx+1"),  # repeated address input
        ("3b 44 8a 01 48 8d 49 01 74 02", "rcx=rcx+1"),  # unscaled displacement
        ("85 d2 75 00 48 3b 41 08 48 8d 49 08 72 f6", "do {"),  # additional entry
    ]
    data, entries = program([guarded(code) for code, _ in cases])
    path.write_bytes(data)
    replies = query(exe, path, [f"explain rva:{ip:x} 64" for ip in entries])
    for (code, expected), reply in zip(cases, replies, strict=True):
        assert expected in listing(reply), (code, listing(reply))
    first, raw = query(exe, path, ["explain entry 1 1", "asm func:entry 64"])
    assert first["lines"][0]["rva"] == entries[0]+5 and "while" in first["lines"][0]["text"]
    assert [(line["rva"], line["text"].split()[0]) for line in raw["lines"][2:5]] == [
        (entries[0]+5, "cmp"), (entries[0]+9, "lea"), (entries[0]+13, "jb")], raw


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(sys.argv[1]).resolve()
        path = Path(directory)/"flag-branch.dll"
        steps(exe, path)
        paths(exe, path)
        iterators(exe, path)
        graph_paths(exe, path)
        scans(exe, path)
