"""Static control flow, page anchors and project notes on short alternatives."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_query import program
from cli_views import session_row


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
    for mode in ("explain", "explain detail=full"):
        commands += [f"{mode} {entry:x} 20", f"{mode} {entry:x} 2", "next", "next",
                     f"{mode} {entry:x} 1 2", "asm @1 1", f"{mode} {entry:x} 1 3"]
    commands += [f"explain {x:x} 20" for x in (side, shared, early, chain)]
    out = subprocess.check_output([exe, path, "--json=v1", "--session", "--project=" + str(project)],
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
    assert joined=="if (!r8d) ret\nif ecx {\n mem32[rdx]=1\n ret\n}\nmem32[rdx]=2\nret", joined
    physical = subprocess.check_output([exe, path, "--json=v1", "--session=full"], input=f"explain detail=full {shared:x} 40\n".encode())
    shared_text = "\n".join(row["text"] for row in json.loads(physical)["lines"])
    assert f"goto L{shared+23:x}" in shared_text and f"L{shared+23:x}:" in shared_text, shared_text
    assert "\n ret\n}\nmem32[rdx]=2" in returned, returned
    assert "if edx && ecx {" in both and "} else {" in both, both

    # A final INT3 has no local fall-through within this recorded extent.
    # It still carries an explicit interruption warning. An earlier INT3 or
    # a separate unresolved exit must keep the original branch and label.
    # Keep the original TEST as well if INT3 can observe its flags.
    guard="85 c9 74 02 89 02 "
    image, targets=program([bytes.fromhex(guard+ending) for ending in
                            ("01 d0 cc", "01 d0 cc c3", "39 d0 74 01 cc ff e0", "01 d0 cd 2e c3", "cc")])
    path.write_bytes(image)
    commands=[f"explain detail=full {ip:x} 20" for ip in targets]
    result=subprocess.check_output([exe,path, "--json=v1","--session=full"],timeout=30,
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
    commands = [f"{mode} {ip:x} 40" for mode in ("explain", "explain detail=full") for ip in sites]
    # Every page start must keep the original evidence address, including
    # braces that share their address with the actual continuation.
    offsets = [0, 4, 6, 14, 17, 19, 22, 22]
    for mode in ("explain", "explain detail=full"):
        commands += [f"{mode} {sites[3]:x} 1"] + ["next"] * (len(offsets)-1)
        for i in range(len(offsets)):
            commands += [f"{mode} {sites[3]:x} 1 {i}", "asm @1 1"]
    out = subprocess.check_output([exe, path, "--json=v1", "--session"], timeout=30,
                                  input=("\n".join(commands)+"\n").encode())
    answers = [json.loads(line) for line in out.splitlines()]
    assert len(answers) == len(commands) and all("error" not in x for x in answers), answers
    rows = [answer["lines"][0] for answer in answers]
    text = [r["text"] for r in rows]
    assert text[0] == "if ecx {\n [rdx]=eax\n if (r8d) [rdx+4]=eax\n [rdx+8]=eax\n}\nret", text[0]
    assert text[1] == text[0].replace(" [rdx+8]=eax\n", ""), text[1]
    assert text[2].startswith("do {\n") and "\n ecx--\n} while ecx\nret" in text[2], text[2]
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


def check_assignment_choices(exe, root):
    from test_native_callsite import run, text

    def arms(left, right, end="c3", test="85 c9"):
        a, b = bytes.fromhex(left), bytes.fromhex(right)
        return (bytes.fromhex(test+" 74")+bytes([len(a)+2])+a+
                bytes([0xeb, len(b)])+b+bytes.fromhex(end))

    yes = [
        (arms("89 02", "44 89 02"), "mem32[rdx]=(ecx ? eax : r8d)"),
        (arms("8b 42 04 89 02", "c7 02 01000000", "31 c0 c3"), "mem32[rdx]=(ecx ? [rdx+4] : 1)"),
        (arms("8b 02 83 e8 01", "41 8b 00", "89 01 c3"), "eax=(ecx ? [rdx] - 1 : [r8])"),
        (arms("f3 0f 10 02", "f3 41 0f 10 00"), "xmm0={(ecx ? f32[rdx] : f32[r8])}"),
        (arms("f2 0f 10 02", "f2 41 0f 10 00"), "xmm0={(ecx ? f64[rdx] : f64[r8])}"),
        (arms("f3 0f 10 c1", "f3 0f 10 c2"), "xmm0.f32=(ecx ? xmm1.f32 : xmm2.f32)"),
        # The PCs of the two stores differ by nine bytes.
        (arms("89 05 40000000", "44 89 05 37000000"), "mem32[image+0x{:x}]=(ecx ? eax : r8d)"),
    ]
    no = [
        arms("89 02", "66 89 02"),                     # width
        arms("89 02", "41 89 00"),                     # base
        arms("89 02", "44 89 42 04"),                  # displacement
        arms("89 04 4a", "44 89 04 8a"),               # scale
        arms("89 05 40000000", "44 89 05 40000000"),   # distinct RIP-relative cells
        arms("f3 0f 10 02", "f3 0f 10 c2"),           # clear vs preserve high lanes
        arms("f3 0f 10 02", "f2 0f 10 02"),
        arms("f3 0f 10 02", "f3 0f 10 0a"),
        arms("8b 02 83 e8 01", "41 8b 00", "11 c8 c3"),  # carry read at the join
        arms("89 02", "44 89 02", test="ff 0a"),          # update of the same cell
        bytes.fromhex("45 85 c0 74 04")+yes[0][0],         # second entry to the store
    ]
    image, ips = program([body for body, _ in yes]+no)
    path = root/"choices.dll"
    path.write_bytes(image)
    replies = run(exe, path, [f"{mode} {ip:x} 40" for ip in ips for mode in ("explain", "explain detail=full")])
    for ip, (_, expected), small, full in zip(ips, yes, replies[::2], replies[1::2]):
        if "{:x}" in expected:
            expected = expected.format(ip+0x4a)
        assert text(small).splitlines()[0] == expected and small["lines"][0]["rva"] == ip, small
        assert "} else {" in text(full), full
    for small in replies[2*len(yes)::2]:
        assert " ? " not in text(small), small


def check_status_reads(exe, root):
    from test_native_callsite import run, text

    path = root/"status-bits.dll"
    before = "83 f9 04 74 02 89 01 "
    # The opaque call can only depend on defined arithmetic status.
    # Typical array indexing uses IMUL or a fixed shift before the call.
    writers = ("85 d2", "21 da", "09 da", "31 da", "6b d2 1c", "f7 e2",
               "c1 e2 04", "48 c1 ea 03", "c1 fa 02")
    cases = [before+op+" ff d6 c3" for op in writers]
    # An explicit consumer of a bit left undefined keeps the comparison.
    cases += [before+"85 d2 "+read+" c3" for read in ("9f", "9c 58", "75 02 9f c3")]
    cases += [before+"6b d2 1c "+read+" c3" for read in ("0f 94 c0", "0f 9a c0", "0f 98 c0", "9f")]
    cases += [before+"c1 e2 04 0f 90 c0 c3", before+"c1 fa 02 9f c3"]
    cases += [before+"d3 e2 ff d6 c3", before+"c1 e2 20 ff d6 c3"]
    cases += [before+"85 d2 9f 75 f4 c3"]  # an AF reader on the back edge
    image, ips = program([bytes.fromhex(code) for code in cases])
    path.write_bytes(image)
    replies = run(exe, path, [f"explain detail=full {ip:x} 40" for ip in ips])
    for q in replies[:len(writers)]:
        assert "if (ecx != 4) mem32[rcx] = eax;" in text(q) and "flags = cmp32" not in text(q), q
    for q in replies[len(writers):]:
        assert "flags = cmp32(ecx, 4);" in text(q), q

    # A plain callee with a logical prefix can read undefined AF before
    # overwriting it. Do not stop checking after just the logical operation.
    path.write_bytes(program([bytes.fromhex(before+"e8 04 00 00 00 c3"),
                              bytes.fromhex("85 d2 9f c3")])[0])
    q, = run(exe, path, ["explain detail=full 1000 40"])
    assert "flags = cmp32(ecx, 4);" in text(q), q

    # Each transfer targets the following aligned function. INC supplies
    # ZF to another branch but the original carry reaches both of its arms.
    tail = "e9 04000000"
    call = "e8 04000000 "
    split = before+"ff c2 74 02 "
    pairs = [
        (before+tail, "03 c1 c3", True),
        (before+tail, "11 c8 c3", False),                 # ADC
        (before+tail, "85 d2 9f c3", False),              # TEST leaves AF undefined
        (before+tail, "85 d2 74 02 9f c3 c3", False),     # unknown path to LAHF
        (before+call+"c3", "f3 0f 59 c0 c3", True),       # MULSS preserves flags
        (before+call+"11 c8 c3", "f3 0f 59 c0 c3", False),
        (before+call+"c3", "f3 0f 59 c0 0f 45 c3 c3", False),
        (split+"89 12 e9 0e000000", "03 c1 c3", True),
        (split+"eb 02 89 12 e9 0c000000", "03 c1 c3", True),
        (split+"11 c8 e9 0e000000", "03 c1 c3", False),
        (split+"eb 02 11 c8 e9 0c000000", "03 c1 c3", False),
        ("83 39 04 74 02 89 01 "+tail, "03 c1 c3", True),
        ("83 39 04 89 01 74 02 89 02 e9 02000000", "03 c1 c3", False),
        ("83 f9 04 89 c1 74 02 89 02 e9 02000000", "03 c1 c3", False),
    ]
    image, ips = program([bytes.fromhex(body) for a, b, _ in pairs for body in (a, b)])
    path.write_bytes(image)
    replies = run(exe, path, [f"{mode} {ip:x} 40" for ip in ips[::2] for mode in ("explain", "explain detail=full")])
    for (_, _, fold), small, full in zip(pairs, replies[::2], replies[1::2]):
        assert "flags = cmp32(" in text(full), full
        assert text(small).startswith("if (" if fold else "cmp "), small
    # Never re-read the operand after the store or register assignment.
    assert text(replies[-6]).count("mem32[rcx] != 4") == 1
    for q in (replies[-4], replies[-2]):
        assert "if (!ZF)" in text(q), q

    # One path reaches a flag-killing ADD. The other passes through a
    # local TEST before a distinct helper observes undefined AF via LAHF.
    path.write_bytes(program([bytes.fromhex(code) for code in (
        "83 f9 04 74 07 85 d2 e9 14000000 e9 1f000000", "9f c3", "03 c1 c3")])[0])
    q, = run(exe, path, ["explain 1000 40"])
    assert text(q).startswith("cmp ecx, 4\n"), q


def check_shared_comparisons(exe, root):
    from test_native_callsite import run, text

    # Both conditional jumps read the same flags. ADC keeps the carry
    # live on one path, so only the MOV variants may elide the CMP.
    comparisons = {"7c":"i32(edx) >= 4", "72":"u32(edx) >= 4", "73":"u32(edx) < 4",
                   "7e":"i32(edx) > 4", "7f":"i32(edx) <= 4"}
    cases = ["83 fa 04 74 0a "+jump+" 04 "+store+" 01 c3 cc 89 51 04 c3 44 89 41 08 c3"
             for store in ("89", "11") for jump in comparisons]
    # Independent MOV and LEA preserve the operands. A partial write to
    # either byte of DX, an aliasing LEA, or another entry invalidates them.
    cases += [prefix+" 7c 04 89 01 c3 cc 89 51 04 c3" for prefix in
              ("83 fa 04 89 d0", "83 fa 04 8d 42 02", "83 fa 04 b2 03", "83 fa 04 b6 03",
               "83 fa 04 8d 52 02", "74 05 83 fa 04 89 d0")]
    image, ips = program([bytes.fromhex(code) for code in cases])
    path = root/"two-branches.dll"
    path.write_bytes(image)
    rows = [text(r) for r in run(exe, path, [f"explain {ip:x} 40" for ip in ips])]
    count = len(comparisons)
    for i, expr in enumerate(comparisons.values()):
        for t in (rows[i], rows[i+count]):
            assert "edx != 4" in t and expr in t, t
            assert all(t.count(store)==1 for store in ("[rcx]", "[rcx+4]", "[rcx+8]")), t
        assert "cmp edx" not in rows[i], rows[i]
        assert "cmp edx, 4" in rows[i+count] and "adc " in rows[i+count], rows[i+count]
    for t in rows[2*count:2*count+2]:
        assert "i32(edx) >= 4" in t and "cmp edx" not in t, t
    for t in rows[2*count+2:]:
        assert "cmp edx, 4" in t and "i32(edx)" not in t, t


def check_lazy_inputs(exe, root):
    from test_native_callsite import run, text

    # No explicit jumps are left by the first layout. Fold the nested
    # checks only when the next comparison consumes the exact load.
    cases = (
        ("8b 01", "85 c0", "74", "(eax=[rcx])"),
        ("0f b6 01", "83 f8 3c", "74", "(eax=u8([rcx])) != 60"),
        ("48 0f bf 01", "66 83 f8 ff", "74", "(rax=i16([rcx])) != -1"),
        ("0f b6 01", "84 c0", "78", "i8((eax=u8([rcx]))) >= 0"),
        ("8b 01", "83 f8 07", "72", "u32((eax=[rcx])) >= 7"),
        ("8b 01", "0f ba e0 04", "72", "!((eax=[rcx]) & 16)"),
        ("8b 01", "39 c2", "7c", "i32(edx) >= i32((eax=[rcx]))"),
        ("0f b7 01", "66 a9 06 00", "74", "(eax=u16([rcx])) & 6"),
        ("8b 01", "84 c0", "74", None),       # partial comparison
        ("8a 01", "85 c0", "74", None),       # partial write
        ("0f b6 01", "38 e0", "74", None),    # two aliases
        ("0f b6 01", "84 e4", "75", None),    # high byte
        ("8b 01", "39 c0", "74", None),       # would repeat the assignment
        ("8b 01", "39 00", "77", None),       # address uses the new value
    )
    codes = []
    for load, test, branch, _ in cases:
        body = bytes.fromhex(f"{load} {test} {branch} 04 89 02 c3 cc 89 4a 04 c3")
        codes.append(bytes.fromhex("48 85 c9 74")+bytes([len(body)-4])+body)
    image, ips = program(codes)
    path = root/"lazy-inputs.dll"
    path.write_bytes(image)
    replies = run(exe, path, [f"{cmd} {ip:x} 40" for ip in ips
                              for cmd in ("explain detail=full", "explain", "explain detail=full")])
    for i, (_, _, _, term) in enumerate(cases):
        full, brief, again = replies[3*i:3*i+3]
        assert full==again, (full, again)
        t = text(brief)
        assert t.count("[rcx]")==1 and t.count("[rdx]=eax")==1, brief
        if term:
            assert t.startswith("if (rcx && "+term+") {"), brief
        else:
            assert t.startswith("if (rcx) {") and t.count("if (")==2, brief


def check_shared_assignments(exe, root):
    from test_native_callsite import run, text

    # Each branch makes a different write before the common read.
    # A common opcode is insufficient if the base, displacement, width,
    # destination or continuation differs.
    def arms(last):
        data = bytearray()
        pending = []
        for i, op in enumerate(("8b 42 18", "8b 42 18", last)):
            if i!=2:
                data += bytes.fromhex("41 83 f8")+bytes([i+1, 0x75, 8])
            data += bytes.fromhex("89 4a")+bytes([4*i])+bytes.fromhex(op)
            if i!=2:
                data += b"\xeb\x00"
                pending.append(len(data)-1)
        for pos in pending:
            data[pos] = len(data)-1-pos
        return bytes(data)+bytes.fromhex("89 42 20 c3")

    variants = ("8b 42 18", "8b 42 19", "8b 41 18", "8b 4a 18", "0f b7 42 18", "8b 42 18 c3")
    image, ips = program([arms(op) for op in variants])
    path = root/"shared-assignments.dll"
    path.write_bytes(image)
    rows = run(exe, path, [session_row(cmd, f"{ip:x} 40") for ip in ips
                           for cmd in ("asm func:", "explain", "asm func:")])
    for i, ip in enumerate(ips):
        assembly, brief, again = rows[3*i:3*i+3]
        assert assembly==again and text(assembly).count("mov eax, [rdx+0x18]")>=2, assembly
        t = text(brief)
        assert all(t.count(write)==1 for write in ("[rdx]=ecx", "[rdx+4]=ecx", "[rdx+8]=ecx")), t
        if not i:
            assert t.count("eax=[rdx+24]")==1 and t.endswith("}\neax=[rdx+24]\n[rdx+32]=eax\nret"), t
            assert "else if" in t and "goto" not in t, t
        elif i==5:
            assert t.count("eax=[rdx+24]")==2 and "eax=[rdx+24]\n  ret" in t, t
            assert t.endswith("eax=[rdx+24]\n[rdx+32]=eax\nret"), t
        else:
            assert ("eax=[rdx+25]", "eax=[rcx+24]", "ecx=[rdx+24]", "eax=u16([rdx+24])")[i-1] in t, t


def check_shared_flag_tails(exe, root):
    from test_native_callsite import run, text

    # Each arm writes a different field and then branches to the same
    # two exits. Both ADCs observe the comparison's carry.
    def pair(left="", right="", compare="39 f9", branch="74", first_test="39 f9"):
        first = bytes.fromhex(f"89 42 10 {left} {first_test} 75")
        second = bytes.fromhex(f"89 4a 14 {right} {compare} {branch}")
        yes = bytes.fromhex("11 02 c3")
        return (bytes.fromhex("45 85 c0 74")+bytes([len(first)+1+len(yes)])+
                first+bytes([len(yes)+len(second)+1])+yes+
                second+bytes([255-len(yes)-len(second)])+bytes.fromhex("11 42 04 c3"))

    # For RIP-relative loads equal bytes mean *different* addresses.
    load = "8b 05 00 01 00 00"
    cases = [pair(), pair("0f b6 01", "0f b6 01"), pair(load, "8b 05 f0 00 00 00"),
             pair(load, load), pair(compare="39 f1"), pair(branch="75"),
             # Same RIP-relative location, incompatible transfer or operand.
             pair(first_test="3b 0d 00 01 00 00", compare="3b 0d f2 00 00 00", branch="75"),
             pair(first_test="3b 0d 00 01 00 00", compare="3b 35 f2 00 00 00")]
    image, ips = program(cases)
    path = root/"shared-flag-tails.dll"
    path.write_bytes(image)
    replies = run(exe, path, [session_row(cmd, f"{ip:x} 40") for ip in ips
                              for cmd in ("asm func:", "explain", "asm func:")])
    for i, ip in enumerate(ips):
        asm, brief, again = replies[3*i:3*i+3]
        assert asm==again and text(asm).count("cmp ")==2, asm
        t = text(brief)
        assert t.count("[rdx+16]=eax")==t.count("[rdx+20]=ecx")==1 and t.count("adc ")==2, brief
        if i>=6:
            assert t.count("cmp ")==2 and t.count(f"[0x{0x140000000+ip+0x10e:x}]")==2, t
        elif i<4:
            assert t.count("cmp ecx, edi")==1 and "goto" not in t and "if (ecx == edi)" in t, t
        else:
            assert t.count("cmp ecx,")==2, t
        if i==1:
            assert t.count("eax=u8([rcx])")==1, t
        if i in (2, 3):
            assert t.count("eax=[image+")==i-1 and f"eax=[image+0x{ip+0x10e:x}]" in t, t
        if i==3:
            assert f"eax=[image+0x{ip+0x11e:x}]" in t, t


def check_flag_paths(exe, root):
    from test_native_callsite import run, text

    path = root/"flag-paths.dll"
    # A MOV preserves all flags. One layout skips a store, the other
    # jumps to a physically detached else arm and then rejoins.
    tests = ("OF", "!OF", "CF", "!CF", "ZF", "!ZF", "CF || ZF", "!(CF || ZF)",
             "SF", "!SF", "PF", "!PF", "SF != OF", "SF == OF", "ZF || SF != OF", "!ZF && SF == OF")
    cases = [bytes.fromhex(f"89 d0 {0x70+i:x} " + suffix)
             for i in range(16) for suffix in ("02 89 01 c3", "06 89 01 89 51 04 c3 89 02 eb f8")]
    image, ips = program(cases)
    path.write_bytes(image)
    replies = run(exe, path, [f"explain {ip:x} 32" for ip in ips])
    for i in range(16):
        single, either = map(text, replies[2*i:2*i+2])
        assert all("inline assembly" not in q["scope"] for q in replies[2*i:2*i+2])
        guard = f"if ({tests[i ^ 1]})"
        assert guard+" [rcx]=eax" in single, single
        assert guard+" {\n [rcx]=eax\n} else {\n [rdx]=eax\n}\n[rcx+4]=edx" in either, either

    # A register-only comparison may cross independent moves. Reject a
    # partial alias, a memory read, a live AF or a second path into a gap.
    samples = ("39 d0 89 01 74 05 89 02 89 51 04 c3",
               "45 85 c0 89 01 44 8d 4a 02 74 02 89 02 c3",
               "39 d0 f3 0f 10 01 0f 28 c8 74 02 89 02 c3",  # independent XMM reload and copy
               "39 d0 66 0f 7e c0 74 02 89 02 c3",  # MOVD overwrites EAX
               "39 d0 b4 01 74 02 89 02 c3", "39 d0 66 89 ca 74 02 89 02 c3",
               "39 10 89 01 74 02 89 02 c3", "39 d0 89 01 74 02 89 02 9f c3",
               "72 02 39 d0 89 01 74 02 89 02 c3")
    image, ips = program(list(map(bytes.fromhex, samples)))
    path.write_bytes(image)
    replies = run(exe, path, [f"explain detail=full {ip:x} 32" for ip in ips])
    first, second = map(text, replies[:2])
    assert "if (eax != edx) {" in first and "flags =" not in first, first
    assert "if (r8d != 0) mem32[rdx] = eax;" in second and "test32" not in second, second
    reload = text(replies[2])
    assert "xmm0" in reload and "xmm1" in reload and "if (eax != edx)" in reload and "flags =" not in reload, reload
    pages = run(exe, path, [f"explain detail=full {ips[0]:x} 1", "next"])
    assert [page["lines"][0]["rva"]-ips[0] for page in pages] == [2, 4], pages
    for item in replies[3:]:
        assert "flags = cmp32" in text(item) and "ZF" in text(item), item


def check_float_pairs(exe, root):
    from test_native_callsite import run, text

    path = root/"measurements.dll"
    jumps = (0x72, 0x73, 0x76, 0x77, 0x7a, 0x7b, 0x74, 0x75)
    pairs = [(a, b, skip) for a in jumps for b in jumps for skip in (False, True)]
    compare = bytes.fromhex("0f 2e 01")
    bodies = [compare + bytes((a, 2 if skip else 4, b, 2, 0x89, 2, 0xc3)) for a,b,skip in pairs]
    image, ips = program(bodies)
    path.write_bytes(image)

    # Logical outcomes of UCOMISS, including the unordered case. Evaluate
    # the two physical jumps independently of the expression printed by DFA.
    def taken(jump, x):
        pf = x != x
        cf, zf = x < 0 or pf, x == 0 or pf
        return dict(zip(jumps, (cf, not cf, cf or zf, not (cf or zf), pf, not pf, zf, not zf)))[jump]

    values = (-1., 0., 1., float("nan"))
    expressions = {}
    for name, op in (("<", float.__lt__), ("==", float.__eq__), ("<=", float.__le__),
                     (">", float.__gt__), (">=", float.__ge__), ("!=", float.__ne__),
                     ("isunordered", lambda x,y: x!=x or y!=y),
                     ("islessgreater", lambda x,y: x<y or x>y)):
        fn = name.startswith("is")
        expr = name+"(xmm0.f32, f32[rcx])" if fn else "xmm0.f32 "+name+" f32[rcx]"
        expressions[expr] = [op(x, 0.) for x in values]
        expressions["!"+expr if fn else "!("+expr+")"] = [not op(x, 0.) for x in values]
    for mode in ("explain detail=full", "explain"):
        replies = run(exe, path, [f"{mode} {ip:x} 20" for ip in ips])
        for (a,b,skip), reply in zip(pairs,replies):
            body = text(reply)
            stores = [skip if taken(a,x) else not taken(b,x) for x in values]
            if len(set(stores)) == 1:
                assert "ucomiss" in body, (a,b,skip,body)
                continue
            store = "mem32[rdx] = eax;" if mode=="explain detail=full" else "[rdx]=eax"
            assert body.startswith("if (") and (") "+store+"\n") in body, (a,b,skip,body)
            expr = body[4:body.index(") "+store)]
            assert expressions.get(expr) == stores and body.count("[rcx]")==1, (a,b,skip,body,stores)

    cases = ("66 0f 2e c1 7a 04 75 02 89 02 c3",
             "66 0f 2e c1 7a 02 74 02 89 02 c3",
             "0f 2e 01 7a 04 75 02 89 02 11 d0 c3",  # ADC after the join
             "45 85 c0 74 05 0f 2e 01 7a 04 75 02 89 02 c3",  # extra entry at JNE
             "0f 2e 01 7a 06 75 02 89 02 89 0a c3",  # different destinations
             "0f 2e 01 7a 02 74 02 11 d0 c3")  # CF needed on the bypass
    image, ips = program([bytes.fromhex(code) for code in cases])
    path.write_bytes(image)
    equal, unequal, *kept = map(text,run(exe,path,[f"explain {ip:x} 20" for ip in ips]))
    assert "if (xmm0.f64 == xmm1.f64)" in equal and "if (xmm0.f64 != xmm1.f64)" in unequal
    assert all("ucomiss" in body for body in kept), kept


def check_bit_conditions(exe, root):
    from test_native_callsite import run, text

    path = root/"bits.dll"
    guard = "73 02 89 02 c3"
    samples = ("66 0f a3 c8 "+guard, "83 e1 07 0f a3 c8 "+guard,
               "48 0f a3 c8 72 02 89 02 c3",  # inverse guard
               "66 0f ba e0 21 "+guard, "48 0f ba e0 ff "+guard,
               "39 f7 0f a3 c8 73 02 89 02 0f 94 c0 c3",  # SETZ sees the earlier CMP
               "0f a3 08 "+guard,  # a memory bit string can cross a word boundary
               "0f a3 c8 76 02 89 02 c3",  # JBE also consumes ZF
               "0f a3 c8 73 02 89 02 11 d0 c3",  # ADC still consumes CF
               "0f a3 c8 73 02 89 02 9f c3",  # LAHF observes additional flags
               "45 85 c0 74 03 0f a3 c8 "+guard)  # another entry at JNB
    image, ips = program(list(map(bytes.fromhex, samples)))
    path.write_bytes(image)
    replies = run(exe, path, [f"explain detail=full {ip:x} 30" for ip in ips])
    narrow, ordinary, inverse, low, high, preserved, *raw = map(text, replies)
    assert "((u16(ax) >> (cx & 15)) & 1) != 0" in narrow, narrow
    assert "((u32(eax) >> (ecx & 31)) & 1) != 0" in ordinary and "ecx &= 7" in ordinary, ordinary
    assert "((u64(rax) >> (rcx & 63)) & 1) == 0" in inverse, inverse
    assert "(ax & 2) != 0" in low and "(rax & 0x8000000000000000) != 0" in high, (low, high)
    assert "cmp32(edi, esi)" in preserved and "setz" in preserved, preserved
    assert all("bt " in body for body in raw), raw
    brief, evidence = run(exe, path, [f"explain {ips[3]:x} 30", "asm func:1000 30"])
    assert "if (ax & 2)" in text(brief) and "bt ax, cx" in text(evidence), (brief, evidence)


def check_float_back_edges(exe, root):
    from test_native_callsite import run, text

    path = root/"scan.dll"
    # Jump back for unequal or unordered inputs, or skip the back edge
    # for unordered inputs and repeat only for equality.
    first = "89 02 89 0a 0f 2e 01 7a f7 75 f5 "
    second = "89 02 89 0a 66 0f 2e 01 7a 02 74 f4 "
    samples = (first+"c3", second+"c3", first+"11 d0 c3", second+"11 d0 c3",
               "45 85 c0 74 09 "+first+"c3")  # another entry at JNE
    image, ips = program(list(map(bytes.fromhex, samples)))
    path.write_bytes(image)
    for mode in ("explain detail=full", "explain"):
        replies = run(exe, path, [f"{mode} {ip:x} 30" for ip in ips])
        either, bypass, *raw = map(text, replies)
        assert "} while (xmm0.f32 != f32[rcx])" in either and either.count("[rcx]")==1, either
        assert "} while (xmm0.f64 == f64[rcx])" in bypass and bypass.count("[rcx]")==1, bypass
        assert all("ucomis" in body and body.count("[rcx]")==1 for body in raw), raw


def check_compact_label(exe, root):
    from test_native_callsite import run, text

    path = root/"discount.dll"
    path.write_bytes(program([bytes.fromhex("75 02 8b 01 89 02 31 c0 c3")])[0])
    full, first, load, label, store, expanded, again = run(exe, path, [
        "explain 1000 20", "explain 1000 1", "next", "next", "asm @1 1",
        "explain detail=full 1000 20", "explain 1000 20"])
    assert text(full).splitlines()[:3] == list(map(text, (first,load,label)))
    assert text(label) == "L1004: [rdx]=eax" and text(store) == "mov [rdx], eax"
    assert store["lines"][0]["rva"] == label["lines"][0]["rva"] == 0x1004
    assert "L1004:\nmem32[rdx] = eax;" in text(expanded)
    assert text(again) == text(full)


def check_rotated_loops(exe, root):
    from test_native_callsite import run, text

    path = root/"measure.dll"
    simple = "eb 04 89 01 ff ca 85 d2 75 f8 c3"
    rows = (simple,
            "eb 09 89 01 45 85 c0 74 06 ff ca 85 d2 75 f3 c3",
            "eb 04 89 01 ff ca 8b 42 04 85 d2 75 f5 c3",
            "45 85 c0 74 04 "+simple,  # another entry to the decrement
            "eb 04 89 01 ff ca 8b 12 85 d2 75 f6 c3",
            # Both the initial JMP and an inner conditional reach the test.
            "eb 0d ff ca 45 85 c0 74 06 85 c0 74 06 89 01 85 d2 75 ef c3")
    image, ips = program([bytes.fromhex(code) for code in rows])
    path.write_bytes(image)
    commands = [f"explain {ip:x} 40" for ip in ips]
    commands += ["explain detail=full 1000 40", "explain 1000 1", "next", "next", "next", "next",
                 "explain 1000 1 0", "asm @1 1", "explain 1000 40", "explain detail=full 1000 40"]
    answers = run(exe,path,commands)
    basic, leave, prefix, side, update, skip = map(text,answers[:len(rows)])
    assert basic == "while (edx) {\n [rcx]=eax\n edx--\n}\nret", basic
    assert "if (!r8d) break" in leave and "goto" not in leave, leave
    assert prefix.startswith("while (true) {\n eax=[rdx+4]\n if (!edx) break\n"), prefix
    assert "while" not in side and f"L{ips[3]+9:x}:" in side, side
    assert update.count("[rdx]")==1 and update.index("[rdx]")<update.index("[rcx]"), update
    assert "if (!r8d) continue" in skip and "if (!eax) break" in skip, skip
    rest = answers[len(rows):]
    assert "goto L1006" in text(rest[0]) and "goto L1002" in text(rest[0]), rest[0]
    assert "\n".join(map(text,rest[1:6])) == basic
    assert [r["lines"][0]["rva"]-0x1000 for r in rest[1:6]] == [6,2,4,8,10]
    assert text(rest[6]) == "while (edx) {" and text(rest[7]) == "test edx, edx"
    assert text(rest[-2]) == basic and text(rest[-1]) == text(rest[0])
    annotated, = run(exe,path,["explain 1000 40"],"1006 ; before each iteration\n")
    assert text(annotated).count("// before each iteration")==1 and "goto L1006" in text(annotated)


def check_memory_conditions(exe, root):
    from test_native_callsite import run, text

    path = root/"counters.dll"
    dec = "48 83 29 01 "
    guard = "74 02 89 02 c3"
    rows = (dec+guard,
            "66 ff 02 75 02 89 01 c3",
            "80 61 03 7f 78 02 89 02 c3",
            "31 11 75 02 89 02 c3",
            "85 c9 74 08 "+dec+guard,  # first test skips the update and store
            "89 02 "+dec+"75 f8 c3",
            "f0 "+dec+guard,           # atomic decrement
            dec+"74 02 89 02 11 c0 c3",  # carry remains live
            "85 c0 74 04 "+dec+guard, # second entry directly into JZ
            dec+"72 02 89 02 c3",     # unsigned borrow
            "48 83 01 ff 75 02 89 02 c3",
            "85 c9 74 06 "+dec+guard,  # bypass only the update
            "89 11 "+dec+"74 01 c3 48 8b 41 08 ff 50 30 c3",  # conditional block
            "89 11 "+dec+"75 02 ff d2 c3",                # conditional call
            "89 11 "+dec+"75 02 ff d2 11 c0 c3",           # carry read after the call
            "89 11 "+dec+"74 01 c3 48 8b 41 08 ff 60 30")  # unresolved indirect tail
    data, sites=program([bytes.fromhex(s) for s in rows])
    path.write_bytes(data)
    modes=("explain detail=full","explain","asm func:","explain detail=full")
    answers=run(exe,path,[session_row(mode, f"{ip:x} 40") for ip in sites for mode in modes])
    full, compact, raw, repeated=[list(map(text,answers[i::4])) for i in range(4)]
    assert full==repeated
    assert "if (--mem64[rcx] != 0)" in full[0] and full[0].count("mem64[rcx]")==1, full[0]
    assert "if (++mem16[rdx] == 0)" in full[1], full[1]
    assert "i8((mem8[rcx+3] &= 127)) >= 0" in full[2], full[2]
    assert "(mem32[rcx] ^= edx) == 0" in full[3], full[3]
    assert "ecx != 0 && --mem64[rcx] != 0" in full[4], full[4]
    assert "while (--mem64[rcx] != 0)" in full[5], full[5]
    assert "--mem64[rcx]" in compact[0] and "sub qword ptr [rcx]" in raw[0], (compact[0],raw[0])
    for item in full[6:10]:
        assert "--mem64[rcx]" not in item and "sub qword ptr [rcx]" in item, item
    assert "(mem64[rcx] -= 1) == 0" in full[10], full[10]
    assert "&&" not in full[11] and full[11].count("--mem64[rcx]")==1, full[11]
    for index in (12,13):
        assert "sub qword ptr [rcx]" in full[index] and "ZF" in full[index], full[index]
        assert compact[index].count("(mem64[rcx]-=1) == 0")==1 and "ZF" not in compact[index], compact[index]
        assert "inline assembly" not in answers[index*4+1]["scope"], answers[index*4+1]
    assert "sub qword ptr [rcx]" in compact[14] and "adc" in compact[14], compact[14]
    assert "sub qword ptr [rcx]" in compact[15] and "partial:" in answers[15*4+1]["scope"]
    assert "sub qword ptr [rcx]" in compact[7] and "adc" in compact[7], compact[7]
    note,=run(exe,path,["explain detail=full 1000"],"1004 ; at zero\n")
    assert text(note).count("// at zero")==1 and "--mem64" not in text(note), note


def check_conditional_entry(exe, root):
    from test_native_callsite import run, text

    path = root/"walk.dll"
    # Test before the first read, separate test after the update, and
    # a common exit which must remain reachable from both places.
    split = "85 d2 75 08 eb 0e 8b 12 85 d2 74 08 83 3a 03 75 f5 8b 02 c3 31 c0 c3"
    early = "eb 04 89 01 ff ca 45 85 c0 74 04 85 d2 75 f3 89 11 c3"
    bare = "85 d2 75 04 eb 07 8b 12 83 3a 03 75 f9 c3"
    rows = (split, early, bare,
            "45 85 c0 74 04 "+bare,  # independent jump to the bypass JMP
            "45 85 c0 74 06 "+bare,  # independent jump to the update
            "45 85 c0 74 0a 89 01 "+bare,  # independent jump skipping a store
            "45 85 c0 74 08 "+bare)  # two checks feeding a single gate
    data, sites = program([bytes.fromhex(s) for s in rows])
    path.write_bytes(data)
    commands = [f"explain {ip:x} 50" for ip in sites]
    commands += ["explain detail=full 1000 50", "explain 1000 1", "next", "asm @1 1", "explain 1000 50"]
    replies = run(exe,path,commands)
    walk, two, direct, *extra = map(text,replies[:len(rows)])
    assert walk == ("if (!edx) return 0\nwhile (mem32[rdx] != 3) {\n edx=[rdx]\n"
                    " if (!edx) return 0\n}\nreturn mem32[rdx]"), walk
    assert two == "while (r8d && edx) {\n [rcx]=eax\n edx--\n}\n[rcx]=edx\nret", two
    assert direct == "if (edx) {\n while (mem32[rdx] != 3) {\n  edx=[rdx]\n }\n}\nret", direct
    # An entry at the test is valid. An entry at the update must
    # still bypass the test and keep its separate destination.
    bypass, update, store = extra[:3]
    b,c=sites[4:6]
    assert bypass == ("if (r8d && edx) {\n while (mem32[rdx] != 3) {\n"
                      "  edx=[rdx]\n }\n}\nret"), bypass
    assert "while (" not in update and f"L{b+11:x}: edx=[rdx]" in update, update
    assert store == ("if (r8d) {\n [rcx]=eax\n"
                     " if (!edx) ret\n}\nwhile (mem32[rdx] != 3) {\n"
                     " edx=[rdx]\n}\nret"), store
    page, source, end = run(exe, path, [f"explain {c:x} 1 2", "asm @1 1", f"asm {c+20:x} 1"])
    assert text(page)==" if (!edx) ret" and text(source)=="test edx, edx" and text(end)=="ret", source
    assert extra[3] == direct.replace("if (edx)", "if (!r8d || edx)"), extra
    full, first, second, ins, again = map(text,replies[len(rows):])
    assert "goto L100c" in full and "goto L1006" in full and walk==again, full
    assert walk.startswith(first+"\n"+second+"\n") and ins.startswith("cmp "), ins
    note, = run(exe,path,["explain 1000 50"],"1004 ; bypass\n")
    assert text(note).count("// bypass")==1 and "goto L100c" in text(note), note


def check_guarded_loops(exe, root):
    from test_native_callsite import run, text

    path = root/"scan.dll"
    # First test at the header, after a read, merged tests, two back
    # edges, and a second entry that bypasses the proposed header.
    rows = ("85 d2 74 09 89 01 ff ca 45 85 c0 75 f3 c3",
            "8b 01 85 c0 74 08 89 02 48 83 c1 04 eb f2 c3",
            "8b 01 85 c0 74 0f 85 d2 74 0b 89 02 48 83 c1 04 45 85 c0 75 eb c3",
            "ff ca 74 0f 45 85 c0 74 f7 89 01 48 83 c1 04 85 d2 75 ed c3",
            "45 85 c9 74 04 85 d2 74 09 89 01 ff ca 45 85 c0 75 f3 c3")
    data, sites = program([bytes.fromhex(s) for s in rows])
    path.write_bytes(data)
    commands = [f"explain {ip:x} 30" for ip in sites]
    commands += ["explain detail=full 1000 30", "explain 1000 1 3", "asm @1 2", "explain 1000 30",
                 "explain detail=full 1000 30"]
    answers = run(exe, path, commands)
    header, load, merged, two, shared = map(text, answers[:len(rows)])
    assert header == "while (edx) {\n [rcx]=eax\n edx--\n if (!r8d) break\n}\nret", header
    assert load == "while ((eax=[rcx])) {\n [rdx]=eax\n rcx+=4\n}\nret", load
    assert merged == ("while ((eax=[rcx]) && edx) {\n [rdx]=eax\n rcx+=4\n"
                      " if (!r8d) break\n}\nret"), merged
    assert two.count("if (!edx) break")==2 and "if (!r8d) continue" in two and "goto" not in two, two
    assert "while" not in shared and f"L{sites[4]+9:x}:" in shared, shared
    full, page, raw, again, full2 = answers[len(rows):]
    assert full==full2 and "goto L100d" in text(full) and text(again)==header
    assert page["lines"][0]["rva"]==raw["lines"][0]["rva"]==0x1008
    assert "if (!r8d) break" in text(page) and "test r8d" in text(raw)
    notes, = run(exe, path, ["explain 1000 30"], "1004 ; write current value\n")
    assert text(notes).count("// write current value")==1 and "goto L100d" in text(notes)


def check_detached(exe, root):
    code = "85 c9 74 04 89 42 08 c3 89 02 eb f8"
    image, sites = program([bytes.fromhex(s) for s in (
        code,
        "85 c9 74 06 89 02 89 42 08 c3 89 42 04 eb f7",
        "45 85 c0 74 08 "+code,
        "85 c9 74 09 89 42 08 85 d2 74 02 89 02 89 02 eb f3",
    )])
    path = root/"prices.dll"
    path.write_bytes(image)
    commands = ["explain detail=full 1000 30", "explain 1000 30", "explain detail=full 1000 30", "explain 1000 30"]
    commands += ["explain 1000 1", "next", "next"]
    commands += ["explain 1000 1 0", "asm @1 2", "explain detail=full 1000 1 5", "asm @1 1"]
    commands += [f"explain {ip:x} 40" for ip in sites[1:]]

    def query(args, project=None):
        flags = ["--project="+str(project)] if project else []
        raw = subprocess.check_output([exe, path, "--json=v1", "--session", *flags],
                                      input=("\n".join(args)+"\n").encode(), timeout=30)
        return [json.loads(line)["lines"][0] for line in raw.splitlines()]

    rows = query(commands)
    physical, logical = rows[:2]
    assert rows[2:4] == rows[:2] and "goto L1008" in physical["text"], rows[:4]
    assert logical["text"] == "if (!ecx) [rdx]=eax\n[rdx+8]=eax\nret", logical
    assert "\n".join(row["text"] for row in rows[4:7]) == logical["text"]
    assert [r["rva"] for r in rows[4:7]] == [0x1000,0x1004,0x1007]
    # The guard stays at the test. Its detached write keeps its own
    # anchor in the physical view, including across a change of mode.
    assert rows[7] == rows[4] and rows[8] == {"rva":0x1000, "text":"test ecx, ecx"}
    assert rows[9]["rva"] == 0x1008 and rows[10] == {"rva":0x1008, "text":"mov [rdx], eax"}
    both, tests, other = [r["text"] for r in rows[-3:]]
    assert both == "if ecx {\n [rdx]=eax\n} else {\n [rdx+4]=eax\n}\n[rdx+8]=eax\nret", both
    assert tests == "if (!r8d || !ecx) [rdx]=eax\n[rdx+8]=eax\nret", tests
    assert f"L{sites[3]+13:x}:" in other, other
    note = root/"prices.dfa"
    note.write_text("1008 ; supplement\n")
    annotated = query(["explain 1000 30"], note)[0]["text"]
    assert "goto L1008" in annotated and annotated.count("// supplement") == 1, annotated


def check_nested_arms(exe, root):
    # An internal forward guard can be in either arm. Its join has no
    # predecessor outside that arm. Keep the independent guard and all
    # its stores when moving the detached code into display order.
    far = "85 c9 74 06 89 02 89 42 08 c3 45 85 c0 74 06 89 42 0c 89 42 10 89 42 04 eb ec"
    near = "85 c9 74 11 45 85 c0 74 06 89 42 0c 89 42 10 89 02 89 42 08 c3 89 42 04 eb f7"
    # Branch directly to the inner continuation, or to its second store.
    data, sites = program([bytes.fromhex(s) for s in
                           (far, near, "45 85 c9 74 15 "+far, "45 85 c9 74 12 "+far)])
    path = root/"nested.dll"
    path.write_bytes(data)

    def run(commands):
        out = subprocess.check_output([exe, path, "--json=v1", "--session"],
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        return [json.loads(l)["lines"][0] for l in out.splitlines()]

    inner = " if r8d {\n  [rdx+12]=eax\n  [rdx+16]=eax\n }\n"
    for i, ip in enumerate(sites[:2]):
        commands = [f"explain detail=full {ip:x}", f"explain {ip:x} 30", f"explain detail=full {ip:x}"]
        full, brief, again = run(commands)
        assert full == again and "goto" in full["text"], full
        expected = ("if ecx {\n" + (inner if i else "") + " [rdx]=eax\n} else {\n" +
                    ("" if i else inner) + " [rdx+4]=eax\n}\n[rdx+8]=eax\nret")
        assert brief["text"] == expected, brief
        pages = run([f"explain {ip:x} 1"]+["next"]*(len(expected.splitlines())-1))
        assert "\n".join(r["text"] for r in pages) == expected, pages
        p = next(r for r in pages if "[rdx+16]" in r["text"])
        assert p["rva"] == ip+(12 if i else 18), p
    for ip in sites[2:]:
        result = run([f"explain {ip:x} 48"])[0]["text"]
        assert "goto" in result and result.count("[rdx+16]")==1, result


def check_detached_chain(exe, root):
    # Both sides of an outer branch have their own detached stores, all
    # continuing at the same final write. One variant has another entry
    # to a detached store, another has an extra edge to the continuation.
    code = "85 c9 74 13 41 83 f8 01 74 17 41 83 f8 02 74 16 89 42 04 89 4a 14 c3 45 85 c9 74 0f 89 42 08 eb f2 89 42 0c eb ed 89 42 10 eb e8 89 42 18 eb e3"
    image, sites = program([bytes.fromhex(prefix+code) for prefix in ("", "85 c0 74 21 ", "85 c0 74 13 ")])
    path = root / "rates.dll"
    path.write_bytes(image)
    offsets = [0,23,28,23,43,23,4,33,10,16,10,38,0,19,22]
    commands = ["explain detail=full 1000 48", "explain 1000 48", "explain detail=full 1000 48"]
    commands += ["explain 1000 1"] + ["next"]*(len(offsets)-1)
    commands += ["explain 1000 1 8", "asm @1 1", "explain 1000 1 4", "asm @1 1"]
    commands += [f"explain {addr:x} 48" for addr in sites[1:]]
    raw = subprocess.check_output([exe,path, "--json=v1","--session"], timeout=30,
                                  input=("\n".join(commands)+"\n").encode())
    rows = [json.loads(line)["lines"][0] for line in raw.splitlines()]
    full, brief, again = rows[:3]
    assert again == full and "goto L1021" in full["text"], full
    pages = rows[3:3+len(offsets)]
    assert [row["rva"]-sites[0] for row in pages] == offsets, pages
    text = brief["text"]
    assert "\n".join(row["text"] for row in pages) == text and "goto" not in text, text
    assert text == ("if !ecx {\n if r9d {\n  [rdx+8]=eax\n } else {\n  [rdx+24]=eax\n }\n"
                    "} else if r8d==1 {\n [rdx+12]=eax\n} else if r8d!=2 {\n [rdx+4]=eax\n"
                    "} else {\n [rdx+16]=eax\n}\n[rdx+20]=ecx\nret"), text
    assert rows[-5]["rva"]==0x100a and rows[-5]["text"].startswith("cmp r8d"), rows[-5]
    assert rows[-3]["rva"]==0x102b and rows[-3]["text"].startswith("mov "), rows[-3]
    side, join = rows[-2]["text"], rows[-1]["text"]
    assert side.count(f"goto L{sites[1]+37:x}")==2 and f"L{sites[1]+37:x}:" in side, side
    assert join.startswith("if eax {") and join.endswith("}\n[rdx+20]=ecx\nret"), join
    assert "goto" not in join and "} else if r8d==1 {" in join, join
    for offset in (4, 8, 12, 16, 20, 24):
        assert join.count(f"[rdx+{offset}]=") == 1, join


def check_detached_exits(exe, root):
    from test_native_callsite import run, text

    # The detached alternative can exit directly, or write a second
    # item and then resume the main path. Neither store may be duplicated.
    rows = ("85 c9 74 06 89 01 89 51 04 c3 45 85 c0 74 fa 89 02 eb f3",
            "85 c9 74 06 89 01 89 51 04 c3 45 85 c0 74 04 89 02 eb f3 89 0a c3",
            "85 c9 74 06 89 01 89 51 04 c3 45 85 c0 74 04 89 02 eb f3 89 0a eb f8")
    image, ips=program([bytes.fromhex(s) for s in rows])
    path=root/"alternatives.dll"
    path.write_bytes(image)
    results=run(exe,path,[f"explain {ip:x} 32" for ip in ips] +
                ["explain detail=full 1000 32", "explain 1000 1"] + ["next"]*7 + ["explain 1000 32"])
    first, child, shared, physical = map(text,results[:4])
    assert "} else {\n if (!r8d) ret\n [rdx]=eax\n}" in first, first
    assert first.endswith("[rcx+4]=edx\nret") and "return " not in first, first
    assert first.count("[rcx]=eax")==first.count("[rcx+4]=edx")==1, first
    assert "goto L100a" in physical and "goto L1006" in physical, physical
    assert "\n".join(map(text,results[4:-1])) == first == text(results[-1])
    assert [r["lines"][0]["rva"]-0x1000 for r in results[4:-1]]==[0,4,10,10,15,17,6,9]
    assert child.count("[rdx]=eax")==child.count("[rdx]=ecx")==1, child
    # Only the returning alternative bypasses the common store.
    assert child == ("if (ecx) {\n [rcx]=eax\n} else {\n if (!r8d) {\n  [rdx]=ecx\n  ret\n }\n"
                     " [rdx]=eax\n}\n[rcx+4]=edx\nret"), child
    assert shared == ("if (ecx) {\n [rcx]=eax\n} else {\n if (!r8d) [rdx]=ecx\n"
                      " [rdx]=eax\n}\n[rcx+4]=edx\nret"), shared
    assert shared.count("[rdx]=eax")==shared.count("[rdx]=ecx")==1, shared
    for note in ("1009 ; end of item\n", "1009 done\n"):
        page, = run(exe, path, ["explain 1000 40"], note)
        assert "goto L1009" in text(page) and "if (!r8d) ret" not in text(page), page
    # Do not hide stack adjustment performed by RET imm16.
    adjusted = rows[0].replace("04 c3", "04 c2 08 00").replace("74 06", "74 08")
    adjusted = adjusted.replace("74 fa", "74 f8").replace("eb f3", "eb f1")
    path.write_bytes(program([bytes.fromhex(adjusted)])[0])
    page, = run(exe, path, ["explain 1000 40"])
    assert "if (!r8d) ret" not in text(page) and "ret " in text(page), page


def check_shared_closes(exe, root):
    # The first two guards have the same continuation. The third one
    # bypasses only the penultimate store.
    common = "85 c9 74 14 89 02 85 d2 74 0e 89 42 04 45 85 c0 74 03 89 42 08 89 42 0c "
    loop = "85 c9 74 06 89 02 ff c9 eb f6 c3"
    codes = (common+"89 42 10 c3", common+"89 42 10 45 85 c9 75 f8 c3",
             loop, "85 d2 74 04 "+loop,  # another edge to the first store
             "83 e1 04 74 03 89 42 04 c3",  # zero flag from an update
             "ff c9 78 03 89 42 04 c3",     # sign flag from a decrement
             "01 d1 74 03 89 42 04 11 d0 c3",  # carries into ADC
             "d3 e0 74 03 89 42 04 c3")        # variable shift can preserve ZF
    image, sites = program([bytes.fromhex(code) for code in codes])
    path = root/"ledger.dll"
    path.write_bytes(image)
    for mode in ("explain", "explain detail=full"):
        commands = [f"{mode} {ip:x} 60" for ip in sites]
        commands += [f"{mode} {sites[0]:x} 1 {i}" for i in range(10)]
        raw = subprocess.check_output([exe, path, "--json=v1", "--session"], timeout=30,
                                      input=("\n".join(commands)+"\n").encode())
        rows = [json.loads(x)["lines"][0] for x in raw.splitlines()]
        nested, joined, top, side, masked, signed, carry, shift = [r["text"] for r in rows[:len(sites)]]
        indent = " " if mode == "explain" else "  "
        def branches(s):
            start = "if " if mode == "explain" else "if ("
            return sum(line.lstrip().startswith(start) and line.endswith(" {") for line in s.splitlines())

        assert branches(nested) == 2 and "goto" not in nested, nested
        assert "\n"+indent+"}\n}\n" in nested, nested
        assert f"L{sites[1]+24:x}:" in joined and branches(joined) == 2, joined
        assert top.startswith("while ecx {" if mode == "explain" else "while (") and "goto" not in top and "ecx--" in top, top
        assert "while" not in side and f"L{sites[3]+8:x}:" in side, side
        assert "if (ecx" in masked and "jz " not in masked, masked
        comparison = "i32(ecx)>=0" if mode=="explain" else "i32(ecx) >= 0"
        assert "if ("+comparison+")" in signed, signed
        assert "add ecx, edx" in carry and "adc eax, edx" in carry, carry
        assert "shl eax, cl" in shift and "if (!ZF)" in shift and "if (eax)" not in shift, shift
        pages = rows[len(sites):]
        assert "\n".join(r["text"] for r in pages) == nested, pages
        assert [r["rva"]-sites[0] for r in pages] == [0,4,6,10,13,21,24,24,24,27], pages


def check_joined_paths(exe, root):
    from test_native_callsite import run, text

    # Each arm either repeats the same test or leaves the loop. The update
    # on the taken arm belongs there, never on the initial entry path.
    loop = "85 c9 75 08 eb 12 89 02 85 c9 74 0c 45 85 c0 74 f5 89 42 08 ff c9 75 f4 89 42 0c c3"
    samples = [loop, loop.replace("85 c9 74", "85 d2 74"), loop.replace("85 c9 75", "85 d2 75"),
               loop.replace("85 c9 74", "84 c9 74"), loop.replace("85 c9 74", "85 c9 75"),
               "85 c9 74 06 89 02 89 42 04 c3 45 85 c0 74 05 89 42 08 eb f2 89 42 0c eb ed"]
    data, addresses = program([bytes.fromhex(s) for s in samples])
    path = root/"joined.dll"
    path.write_bytes(data)
    commands = [f"explain {ip:x} 60" for ip in addresses]
    results = run(exe, path, ["explain detail=full 1000 60", "asm func:1000 60"] + commands +
                  ["explain detail=full 1000 60", "asm func:1000 60", "explain 1000 60"])
    assert results[:2] == results[-3:-1] and results[2] == results[-1]
    assert "goto L100c" in text(results[0]) and "jnz +0x100c" in text(results[1])
    walk, side, entry, width, polarity, split = map(text, results[2:-3])
    assert walk.startswith("while (ecx) {") and "goto" not in walk, walk
    assert "if (!r8d) {\n  [rdx]=eax\n  continue\n }" in walk, walk
    assert walk.endswith(" [rdx+8]=eax\n ecx--\n}\n[rdx+12]=eax\nret"), walk
    for s in (side, entry, width, polarity):
        assert not s.startswith("while (ecx)") and s.count("[rdx]=")==s.count("[rdx+8]=")==1, s
    assert "if (ecx)" in split and "if (r8d)" in split and "goto" not in split, split
    assert split == ("if (ecx) {\n [rdx]=eax\n} else if (r8d) {\n [rdx+8]=eax\n"
                     "} else {\n [rdx+12]=eax\n}\n[rdx+4]=eax\nret"), split
    pages = run(exe, path, ["explain 1000 1"]+["next"]*(len(walk.splitlines())-1))
    assert "\n".join(map(text,pages)) == walk
    anchors = {text(r).strip():r["lines"][0]["rva"] for r in pages}
    assert [anchors[k] for k in ("while (ecx) {","[rdx]=eax","[rdx+8]=eax","[rdx+12]=eax")] == [
        0x1000, 0x1006, 0x1011, 0x1018]
    annotated, = run(exe, path, ["explain 1000 60"], "1006 ; update only\n")
    assert text(annotated).count("// update only")==1 and "goto L1006" in text(annotated)

    # A branch at the end of the first arm targets the shared store.
    # Neither outcome can enter the other arm, even on a second lap.
    crossing = bytes.fromhex("85 c9 74 0f 89 01 45 85 c0 75 00 89 59 04 85 d2 75 ee c3 89 51 08 eb f3")
    path.write_bytes(program([crossing])[0])
    branch, = run(exe, path, ["explain 1000 60"])
    assert text(branch) == """do {
 if (ecx) {
  [rcx]=eax
  if (r8d) goto L100b
 } else {
  [rcx+8]=edx
 }
 L100b: [rcx+4]=ebx
} while (edx)
ret""", branch


def check_shared_update(exe, root):
    from test_native_callsite import run, text

    # Initial entry jumps past both the alternate arm and the common
    # update. Each store is a distinct event, including both exits.
    code = bytes.fromhex(
        "c7 01 65000000 e9 2c000000 "
        "c7 01 66000000 41 81 f8 2e010000 0f 84 3f000000 "
        "c7 01 67000000 41 81 f8 2f010000 0f 84 33000000 "
        "c7 01 68000000 "
        "c7 01 69000000 41 81 f8 31010000 0f 84 c1ffffff "
        "c7 01 6a000000 41 81 f8 32010000 0f 85 c1ffffff "
        "c7 01 6b000000 c3 c7 01 6c000000 c3")
    path = root/"updates.dll"
    path.write_bytes(program([code])[0])
    queries = ["asm func:1000 64","explain detail=full 1000 64","explain 1000 64"]
    raw, full, compact, again, expanded = run(exe, path, queries+queries[:2])
    assert raw == again and full == expanded
    expected = """mem32[rcx]=101
while (true) {
 mem32[rcx]=105
 if (r8d != 305) {
  mem32[rcx]=106
  if (r8d == 306) break
 } else {
  mem32[rcx]=102
  if (r8d == 302) break
 }
 mem32[rcx]=103
 if (r8d == 303) {
  mem32[rcx]=108
  ret
 }
 mem32[rcx]=104
}
mem32[rcx]=107
ret"""
    assert text(compact) == expected, text(compact)
    pages = run(exe, path, ["explain 1000 1"] + ["next"]*(len(expected.splitlines())-1))
    assert "\n".join(map(text, pages)) == expected
    stores = {text(q).strip(): q["lines"][0]["rva"] for q in pages if "mem32" in text(q)}
    for value in range(101,109):
        assert stores[f"mem32[rcx]={value}"] == 0x1000+code.index(bytes((0xc7,1,value)))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check_shared_update(Path(sys.argv[1]).resolve(), Path(folder))
        check_joined_paths(Path(sys.argv[1]).resolve(), Path(folder))
        check(Path(sys.argv[1]).resolve(), Path(folder))
        check_regions(Path(sys.argv[1]).resolve(), Path(folder))
        check_shared_closes(Path(sys.argv[1]).resolve(), Path(folder))
        check_detached(Path(sys.argv[1]).resolve(), Path(folder))
        check_nested_arms(Path(sys.argv[1]).resolve(), Path(folder))
        check_detached_chain(Path(sys.argv[1]).resolve(), Path(folder))
        check_detached_exits(Path(sys.argv[1]).resolve(), Path(folder))
        check_assignment_choices(Path(sys.argv[1]).resolve(), Path(folder))
        check_status_reads(Path(sys.argv[1]).resolve(), Path(folder))
        check_shared_comparisons(Path(sys.argv[1]).resolve(), Path(folder))
        check_lazy_inputs(Path(sys.argv[1]).resolve(), Path(folder))
        check_shared_flag_tails(Path(sys.argv[1]).resolve(), Path(folder))
        check_shared_assignments(Path(sys.argv[1]).resolve(), Path(folder))
        check_flag_paths(Path(sys.argv[1]).resolve(), Path(folder))
        check_float_pairs(Path(sys.argv[1]).resolve(), Path(folder))
        check_float_back_edges(Path(sys.argv[1]).resolve(), Path(folder))
        check_bit_conditions(Path(sys.argv[1]).resolve(), Path(folder))
        check_compact_label(Path(sys.argv[1]).resolve(), Path(folder))
        check_rotated_loops(Path(sys.argv[1]).resolve(), Path(folder))
        check_conditional_entry(Path(sys.argv[1]).resolve(), Path(folder))
        check_memory_conditions(Path(sys.argv[1]).resolve(), Path(folder))
        check_guarded_loops(Path(sys.argv[1]).resolve(), Path(folder))
    print("[PASS] nested branches, loops, paging and alternate entries")
