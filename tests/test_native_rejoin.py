"""Exercise compact conditions and their source addresses without running the fixtures."""
from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile

from test_native_callsite import run, text
from test_native_paths import encode, expected, reconstruct
from test_native_query import program


def check_guard_actions(exe, root):
    # A compound condition can enter a single operation, or an explicit
    # register write followed by RET. A load keeps its own address and row.
    prefix = "49 89 d3 89 08 4d 89 c2 85 c9 74 04 85 d2 75 03 "
    tail = " 44 89 10 4c 89 58 08 4c 89 48 10 48 89 50 18 c3"
    cases = [("45 89 ca", "r10d=r9d"), ("31 c0 c3", "ret [eax=0]"),
             ("89 d0 c3", "ret [eax=edx]"), ("8b 00 c3", "{\n eax=[rax]\n ret\n}")]
    data, sites = program([bytes.fromhex(prefix+action+tail) for action, _ in cases])
    path = root/"guard-actions.dll"
    path.write_bytes(data)
    for ip, (_, action) in zip(sites, cases):
        full = f"explain detail=full {ip:x} 48"
        before, brief, page, raw, after = run(exe, path, [
            full, f"explain {ip:x} 48", f"explain {ip:x} 1 3", "asm @1 1", full])
        assert before == after and not brief["limited"], brief
        guard = "if (!ecx || !edx) "+action
        assert guard+"\n[rax]=r10d" in text(brief), brief
        assert text(page) == guard.splitlines()[0], page
        assert text(raw) == "test ecx, ecx" and raw["lines"][0]["rva"] == ip+8, raw

    mixed = prefix.replace("85 c9 74 04 85 d2", "39 d1 74 05 3b 50 08")
    data, _ = program([bytes.fromhex(mixed+"45 89 ca"+tail)])
    path.write_bytes(data)
    normal, = run(exe, path, ["explain 1000 1 3"])
    out = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
                                  input=b"explain 1000 1 3\nasm @1 1\n", timeout=30)
    tight, raw = map(json.loads, out.splitlines())
    assert text(normal) == "if (ecx == edx || edx == [rax+8]) r10d=r9d", normal
    assert text(tight) == "if (ecx==edx || edx==[rax+8]) r10d=r9d", tight
    assert raw["lines"][0]["rva"] == normal["lines"][0]["rva"] == 0x1008, raw
    assert text(raw) == "cmp ecx, edx", raw


def check_guards(exe, root):
    # Every block writes a unique value. Reconstruct both outcomes of
    # every test, including a shared continuation and a backward edge.
    graphs = [
        [(True, 8)] + ["next"]*6 + ["ret", "ret"],
        [(False, 8)] + ["next"]*6 + ["ret", "ret"],
        [(True, 11), (False, 10)] + ["next"]*7 + ["ret", "ret", "ret"],
        [(True, 8)] + ["next"]*7 + ["ret"],
        [(True, 8)] + ["next"]*6 + [(False, 9), "ret", "ret"],
        [(True, 8)] + ["next"]*6 + [(False, 0), "ret"],
    ]
    cases = [(graph, indirect) for graph in graphs for indirect in (False, True)]
    data, sites = program([encode(g, set(), memory) for g, memory in cases])
    path = root/"guards.dll"
    path.write_bytes(data)
    modes = ("explain detail=full", "explain", "explain detail=full")
    replies = run(exe, path, [f"{mode} {ip:x} 80" for ip in sites for mode in modes])
    for (graph, _), first, brief, again in zip(cases, replies[::3], replies[1::3], replies[2::3]):
        assert first == again
        assert reconstruct(text(first)) == reconstruct(text(brief)) == expected(graph, set()), brief
        if graph in graphs[:2]:
            # The short exit is first in the compact view only.
            assert text(first).index("102") < text(first).index("109")
            assert text(brief).index("109") < text(brief).index("102")
    pages = run(exe, path, [f"explain 1000 1 {i}" for i in range(6)])
    # The closing brace rejoins at the first store on the long path.
    assert [p["lines"][0]["rva"]-0x1000 for p in pages] == [0, 6, 62, 68, 19, 19]
    marked, = run(exe, path, ["explain 1000 80"], "103e ; alternate store\n")
    assert text(marked).count("// alternate store") == 1
    assert text(marked).index("102") < text(marked).index("109")


def check_polarity(exe, root):
    # The first conditional jumps over RET. All later ones jump back
    # to it. Each comparison reads memory and must remain a distinct event.
    graphs = [[(bool(mask & 1), 2), "ret", (bool(mask & 2), 1),
               (bool(mask & 4), 1), (bool(mask & 8), 1), "ret"] for mask in range(16)]
    data, sites = program([encode(g, {1, 2, 3, 4}, True) for g in graphs])
    path = root/"polarity.dll"
    path.write_bytes(data)
    for graph, reply in zip(graphs, run(exe, path, [f"explain {ip:x} 80" for ip in sites])):
        # Drop the marker store at block 1 so it is a bare return.
        edges = expected(graph, {2, 3, 4})
        want = {k: tuple(None if v == 1 else v for v in pair) for k, pair in edges.items() if k != 1}
        assert reconstruct(text(reply)) == want, reply
        assert text(reply).count(" || ") == 3, reply


def check_short_circuit(exe, root):
    # An absent pointer must skip all reads. The first load can be
    # written as an assignment inside the test, even if it is used later.
    cases = [
        "c6 02 00 48 89 c8 48 85 c9 75 01 c3 80 39 01 75 fa 80 79 01 02 75 f4 48 83 c0 02 c6 02 01 c3",
        "48 85 c9 75 01 c3 48 8b 01 48 85 c0 74 f7 89 10 89 48 04 c3",
        # A dependent memory comparison and an intervening store stay explicit.
        "48 85 c9 75 01 c3 48 8b 01 48 39 00 74 f7 89 10 89 48 04 c3",
        "48 85 c9 75 01 c3 89 01 85 d2 74 f9 89 11 89 51 04 c3",
        # The second path writes a status. RET 8 also differs from RET.
        "48 85 c9 75 01 c3 85 d2 74 06 89 11 89 51 04 c3 31 c0 c3",
        "48 85 c9 75 03 c2 0800 85 d2 75 01 c3 89 11 89 51 04 c3",
        # The final comparison also supplies carry to the following ADC.
        "48 85 c9 75 01 c3 80 39 01 75 fa 80 79 01 02 75 f4 11 11 89 51 04 c3",
    ]
    data, sites = program([bytes.fromhex(s) for s in cases])
    path = root/"ordered.dll"
    path.write_bytes(data)
    a, b, alias, store, status, adjusted, carry = map(text, run(exe, path, [f"explain {ip:x} 80" for ip in sites]))
    assert "if (!rcx || mem8[rcx] != 1 || mem8[rcx+1] != 2) ret" in a and a.count("mem8[rcx") == 2, a
    assert b.startswith("if (!rcx || !(rax=[rcx])) ret\n[rax]=edx") and b.count("[rcx]") == 1, b
    assert "if (!rcx) ret\nrax=[rcx]\nif ([rax] == rax) ret" in alias, alias
    assert "if (!rcx) ret\n[rcx]=eax\nif (!edx) ret" in store, store
    assert "eax=0" in status and "||" not in status, status
    assert "ret 8" in adjusted and "||" not in adjusted, adjusted
    assert "cmp byte ptr [rcx+1], 2\nif (!ZF) ret\nadc [rcx], edx" in carry, carry
    gate, raw = run(exe, path, ["explain 1000 1 2", "asm @1 1"])
    assert gate["lines"][0]["rva"] == 0x1006 and text(raw) == "test rcx, rcx"


def check_two_exits(exe, root):
    # The only local edge skips a return or a tail call. The two target
    # functions either overwrite flags or use the incoming carry.
    one = "80 79 04 00 75 0a c3" + " cc"*9 + " e9 0b000000"
    two = "80 79 04 00 75 0a e9 15000000" + " cc"*5 + " e9 1b000000"
    path = root/"wrappers.dll"
    for leaf, cond in (("01 c8 c3", "if (!mem8[rcx+4]) "), ("11 c8 c3", "cmp byte ptr [rcx+4], 0\nif (ZF) ")):
        data, sites = program([bytes.fromhex(s) for s in (one, leaf, two, leaf, leaf)])
        path.write_bytes(data)
        a, b, tail = run(exe, path, ["explain 1000 80", "explain 1030 80", "explain 1000 1 1"])
        assert text(a) == cond+"ret\njmp +0x1020", a
        assert text(b) == cond+"jmp +0x1050\njmp +0x1060", b
        if leaf.startswith("01"):
            assert tail["lines"][0]["rva"] == sites[0]+16


def check_assignments(exe, root):
    def arms(left, right, end="89 02 c3", test="85 c9"):
        a, b = bytes.fromhex(left), bytes.fromhex(right)
        return bytes.fromhex(test)+bytes([0x74, len(a)+2])+a+bytes([0xeb, len(b)])+b+bytes.fromhex(end)

    # The compiler rounds signed division by two toward zero. A following
    # add can still wrap, as in vector capacity growth.
    half = "89 c8 c1 e8 1f 01 c8 d1 f8"
    wide = "48 89 c8 48 c1 e8 3f 48 01 c8 48 d1 f8"
    growth, initial = half+" 01 c8", "b8 08 00 00 00"
    store64 = "48 89 01 c3"
    def spaced(gap):
        return bytes.fromhex(growth.replace("89 c8", "89 c8 "+gap)+" 89 02 c3")

    yes = [
        (arms(growth, initial), "eax=(ecx ? u32(i32(ecx)/2)+ecx : 8)"),
        (arms(initial, growth), "eax=(ecx ? 8 : u32(i32(ecx)/2)+ecx)"),
        (arms(half, growth), "eax=(ecx ? i32(ecx)/2 : u32(i32(ecx)/2)+ecx)"),
        (bytes.fromhex(growth+" 89 02 c3"), "eax=u32(i32(ecx)/2)+ecx"),
        (bytes.fromhex(wide+" 48 89 02 c3"), "rax=i64(rcx)/2"),
        (bytes.fromhex(wide+" 48 83 e8 03 48 89 02 c3"), "rax=u64(i64(rcx)/2)-3"),
        (spaced("4c 8b 09"), "eax=ecx\nr9=[rcx]\neax=u32(i32(eax)/2)+ecx"),
        (arms("8b 02 83 e0 0f", "31 c0"), "eax=(ecx ? [rdx] & 15 : 0)"),
        (arms("48 8b 02", "48 c1 e0 03", store64), "rax=(ecx ? [rdx] : rax<<3)"),
        # EAX writes replace all of RAX. Keep the source load narrow and
        # preserve sign extension to 32 followed by zero extension to 64.
        (bytes.fromhex("b8 0f 00 00 00 41 39 08 74 03 48 8b 02 "+store64), "rax=(mem32[r8] != ecx ? [rdx] : 15)"),
        (bytes.fromhex("48 89 d0 85 c9 74 03 41 8b 00 "+store64), "rax=(ecx ? u32([r8]) : rdx)"),
        (arms("48 8b 02", "b8 ff ff ff ff", store64), "rax=(ecx ? [rdx] : 0xffffffff)"),
        (arms("8b 02", "49 8b 00", store64), "rax=(ecx ? u32([rdx]) : [r8])"),
        (arms("48 8b 02", "41 0f be 00", store64), "rax=(ecx ? [rdx] : u32(i8([r8])))"),
        (arms("48 8b 02", "31 c0", store64, "39 02 49 8b 18"),
         "cond=[rdx] != eax\nrbx=[r8]\nrax=(cond ? [rdx] : 0)"),
    ]
    no = [
        (arms(growth.replace("1f", "1e"), initial), ">>30"),
        (arms(growth.replace("01 c8", "01 d0", 1), initial), "+edx"),
        (arms(growth.replace("89 c8", "8b 01"), initial), "[rcx]"),
        (arms(half.replace("d1 f8", "c1 f8 02"), initial), ">>2"),
        (arms(half.replace("d1 f8", "48 d1 f8"), initial), "i64(rax)>>1"),
        (bytes.fromhex("85 d2 74 07 "+growth+" 89 02 c3"), "if (edx)"),  # entry at SAR
        (spaced("b1 02"), "cl=2"),
        (spaced("b4 02"), "ah=2"),
        (bytes.fromhex("45 85 c0 74 02")+spaced("45 89 c1"), "if (r8d)"),  # skip the copy
        (arms(half, initial, "11 c8 89 02 c3"), "sar eax, 1"),
        (arms("8b 02", "03 01", "11 c8 89 02 c3"), "add eax, [rcx]"),
        (arms("48 8b 02", "31 c0", "11 c8 "+store64), "xor eax, eax"),
        (arms("48 8b 02", "66 b8 01 00", store64), "ax=1"),
        (arms("48 8b 02", "ba 0f 00 00 00", store64), "edx=15"),
        # The default is observed before the branch or by the selected load.
        (bytes.fromhex("8b 02 85 c9 74 03 49 8b 00 "+store64), "eax=[rdx]"),
        (bytes.fromhex("31 c0 84 e4 74 03 48 8b 02 "+store64), "if (ah)"),
        (bytes.fromhex("b8 0f 00 00 00 85 c9 74 03 48 8b 00 "+store64), "rax=[rax]"),
    ]
    data, ips = program([code for code, _ in yes+no])
    path = root/"assignments.dll"
    path.write_bytes(data)
    replies = run(exe, path, [f"explain {ip:x} 80" for ip in ips])
    for ip, (_, expected), reply in zip(ips, yes, replies):
        assert text(reply).startswith(expected+"\n") and reply["lines"][0]["rva"] == ip, reply
    for (_, evidence), reply in zip(no, replies[len(yes):]):
        assert evidence in text(reply) and " ? " not in text(reply) and "/2" not in text(reply), reply
    full, gate, raw, store, again = run(exe, path, [
        "explain detail=full 1000 80", "explain 1000 1", "asm @1 1", "explain 1000 1 1", "explain detail=full 1000 80"])
    assert full == again and ">> 31" in text(full) and ">> 1" in text(full)
    assert text(gate) == yes[0][1] and text(raw) == "test ecx, ecx"
    assert store["lines"][0]["rva"] == 0x1000+len(yes[0][0])-3
    marked, = run(exe, path, ["explain 1000 80"], "100b ; signed shift\n")
    assert text(marked).count("// signed shift") == 1 and "/2" not in text(marked), marked


def check_half_leaves(exe, root):
    # A leaf can propagate the sign and dividend through independent
    # registers. Equal addresses alone do not identify the same read.
    yes = [
        ("89 c8 c1 e8 1f 01 c8 d1 f8", "return u32(i32(arg1) / 2)"),
        ("48 89 c8 48 c1 e8 3f 48 01 c8 48 d1 f8", "return u64(i64(arg1) / 2)"),
        ("89 ca c1 ea 1f 89 c8 01 d0 d1 f8", "return u32(i32(arg1) / 2)"),
        ("8b 11 89 d0 c1 e8 1f 01 d0 d1 f8", "return u32(i32(mem32[arg1]) / 2)"),
        ("8b 11 89 d0 c1 e8 1f 01 d0 d1 f8 01 d0", "v1 = mem32[arg1]\nreturn u32(u32(i32(v1) / 2) + v1)"),
    ]
    no = [
        "89 c8 c1 e8 1f 01 c8 c1 f8 02",          # another divisor
        "89 c8 c1 e8 1f 01 c8 d1 e8",             # logical shift
        "89 c8 c1 e8 1f 01 c8 48 d1 f8",          # widened sum
        "48 89 c8 48 c1 e8 3f 01 c8 d1 f8",       # narrowed sign
        "89 c8 c1 e8 1f b1 02 01 c8 d1 f8",       # different dividend
        "89 c8 c1 e8 1f 01 c8 b0 00 d1 f8",       # partial result
        "8b 11 8b 01 c1 e8 1f 01 d0 d1 f8",       # separate memory reads
        "8b 54 24 28 8b 44 24 28 c1 e8 1f 01 d0 d1 f8",
    ]
    data, ips = program([bytes.fromhex(s+" c3") for s in [code for code, _ in yes]+no])
    path = root/"halves.dll"
    path.write_bytes(data)
    replies = run(exe, path, [f"{mode} {ip:x} 80" for ip in ips for mode in ("explain", "explain detail=full")])
    for (_, expected), brief, full in zip(yes, replies[::2], replies[1::2]):
        assert text(brief) == expected and " / 2" in text(full), (brief, full)
    for reply in replies[len(yes)*2:]:
        assert " / 2" not in text(reply), reply
    assert text(replies[-3]).count("mem32[arg1]") == 2
    assert text(replies[-1]).count("arg5") == 2


def check_labelled_actions(exe, root):
    # A loop with two entries needs its labels even after the action at
    # the head is shortened. A jump to the consumer must keep it separate.
    cases = [
        ("85 c9 74 09 e8 e7 ff ff ff 85 c0 74 06 ff c3 85 d2 75 f1 c3",
         "if (!call(+0x1000).eax) goto L1023"),
        ("85 c9 74 08 e8 e7 ff ff ff 48 89 c3 ff c6 85 d2 75 f2 c3",
         "rbx=call(+0x1000).rax"),
        ("85 c9 74 05 e8 e7 ff ff ff 48 89 c3 85 d2 75 f4 c3",
         "call +0x1000"),
        ("85 c9 74 12 85 d2 74 08 c7 03 07 00 00 00 eb 06 c7 03 05 00 00 00 ff c6 85 ff 75 e8 c3",
         "mem32[rbx]=(edx ? 7 : 5)"),
    ]
    path = root/"labelled-actions.dll"
    for code, expected in cases:
        path.write_bytes(program([bytes.fromhex("8b 01 c3"), bytes.fromhex(code)])[0])
        full, brief, page, raw, again = run(exe, path, [
            "explain detail=full 1010", "explain 1010", "explain 1010 1 1", "asm @1 1", "explain detail=full 1010"])
        assert full == again and "goto L1014" in text(brief), (full, brief, again)
        assert text(page) == "L1014: "+expected and text(page) in text(brief), brief
        assert raw["lines"][0]["rva"] == 0x1014, raw
        if expected == "call +0x1000":
            assert "L1019: rbx=rax" in text(brief), brief


def check_shared_prefix(exe, root):
    # Both arms load RAX from R8. The longer one also advances R9.
    # If the condition reads memory or an alias of RAX, capture it first.
    arms = " 74 05 49 8b 00 eb 06 49 8b 00 4d 8b 09"
    bodies = ["85 c9"+arms, "85 c9 74 08 49 8b 00 4d 8b 09 eb 03 49 8b 00",
              "83 39 04"+arms, "85 c0"+arms, "85 c9"+arms.replace("00 4d", "01 4d")]
    image, sites = program([bytes.fromhex("89 0a "+s+" 48 89 02 c3") for s in bodies])
    path = root/"shared-prefix.dll"
    path.write_bytes(image)
    replies = run(exe, path, [f"explain {ip:x} 20" for ip in sites])
    for answer, middle in zip(replies, (
            "rax=[r8]\nif (!ecx) r9=[r9]", "rax=[r8]\nif (ecx) r9=[r9]",
            "cond=mem32[rcx] == 4\nrax=[r8]\nif (cond) r9=[r9]",
            "cond=!eax\nrax=[r8]\nif (cond) r9=[r9]")):
        assert text(answer) == "[rdx]=ecx\n"+middle+"\n[rdx]=rax\nret", answer
    assert "rax=[r8]" in text(replies[-1]) and "rax=[r9]" in text(replies[-1]), replies[-1]
    ip = sites[2]
    full, = run(exe, path, [f"explain detail=full {ip:x} 20"])
    assert text(full).count("rax = mem64[r8];") == 2, full
    for skip, offset in enumerate((2, 7, 15), 1):
        page, raw = run(exe, path, [f"explain {ip:x} 1 {skip}", "asm @1 1"])
        assert page["lines"][0]["rva"] == raw["lines"][0]["rva"] == ip+offset, (page, raw)
    note, = run(exe, path, [f"explain {ip:x}"], f"{ip+12:x} ; second load\n")
    assert "second load" in text(note) and text(note).count("rax=[r8]") == 2, note


def check_dispatch(exe, root):
    from test_native_transfer_paths import BASE, program as dispatch

    path = root / "local-cases.dll"
    modes = ["explain detail=full entry 64", "explain entry 64", "explain detail=full entry 64"]
    body = bytes.fromhex("39 d1 44 89 c0 75 03 44 89 0b 89 03 c3")

    def views(data):
        path.write_bytes(data)
        full, brief, again = run(exe, path, modes)
        assert full == again
        replay = run(exe, path, ["asm func:entry 64", *modes])
        assert replay[1:] == [full, brief, again], replay
        return text(full), text(brief)

    # A case can legally enter at CMP. A second case entering at MOV
    # or Jcc carries independent flags and must retain its exact label.
    data = dispatch(bytes.fromhex("83 fa 01 77 3b 89 d2 4c 8d 05 32 10 00 00 "
                                  "49 63 04 90 4c 01 c0 ff e0"))
    data[0x220:0x220+len(body)] = body
    data[0x230] = data[0x240] = 0xc3
    for entry in (0x1030, 0x1022, 0x1025):
        struct.pack_into("<ii", data, 0x440, 0x1020 - 0x2040, entry - 0x2040)
        for view in views(data):
            assert "switch (" in view and "L1020:" in view, view
            assert ("ecx == edx" in view) == (entry == 0x1030), view
            if entry != 0x1030:
                assert f"L{entry:x}:" in view, view

    # A resolved indirect jump enters the same comparison. Retain the
    # annotation while simplifying only the private path following it.
    data = dispatch(bytes.fromhex("ff 25 3a 10 00 00"))
    struct.pack_into("<Q", data, 0x440, BASE + 0x1020)
    data[0x220:0x220+len(body)] = body
    for view in views(data):
        assert view.count(" -> +0x1020") == 1 and "ecx == edx" in view, view

    # An annotated call cannot consume the following conditional choice.
    # A local indirect call into the middle of a comparison is a new root.
    prefix = bytes.fromhex("ff 15 3a 10 00 00")
    choice = bytes.fromhex("b8 01 00 00 00 85 c9 74 05 b8 02 00 00 00 89 03 c3")
    data = dispatch(prefix + choice)
    struct.pack_into("<Q", data, 0x440, BASE + 0x1080)
    full, brief = views(data)
    assert "ecx ? 2 : 1" in brief and full.count(" -> +0x1080") == brief.count(" -> +0x1080") == 1, brief
    marked, = run(exe, path, [modes[1]], "1006 ; initial price\n")
    assert text(marked).count("initial price") == 1, marked
    # The transfer note may belong to an action inside an earlier guard.
    guarded = dispatch(bytes.fromhex("85 d2 74 06 ff 15 36 10 00 00 89 53 08") + choice)
    struct.pack_into("<Q", guarded, 0x440, BASE + 0x1080)
    full, brief = views(guarded)
    assert "ecx ? 2 : 1" in brief and full.count(" -> +0x1080") == brief.count(" -> +0x1080") == 1, brief
    data = dispatch(prefix + body)
    struct.pack_into("<Q", data, 0x440, BASE + 0x1008)
    for view in views(data):
        assert "L1008:" in view and "ecx == edx" not in view and " -> +0x1008" in view, view


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        check_guards(exe, Path(tmp))
        check_guard_actions(exe, Path(tmp))
        check_polarity(exe, Path(tmp))
        check_short_circuit(exe, Path(tmp))
        check_two_exits(exe, Path(tmp))
        check_assignments(exe, Path(tmp))
        check_labelled_actions(exe, Path(tmp))
        check_shared_prefix(exe, Path(tmp))
        check_half_leaves(exe, Path(tmp))
        check_dispatch(exe, Path(tmp))
    print("[PASS] terminal guards, short-circuit exits, conditional assignments and signed halves")
